// Run with a JDK 24+ that supports the input classfile version.
// Reads Code attributes directly, without loading any class from the input JAR.
import java.lang.classfile.ClassFile;
import java.lang.classfile.Instruction;
import java.lang.classfile.Opcode;
import java.lang.classfile.attribute.CodeAttribute;
import java.lang.classfile.instruction.BranchInstruction;
import java.io.IOException;
import java.util.ArrayList;
import java.util.jar.JarFile;

public final class CheckLayout {
    private record Jump(int from, int to) {}

    private int methods;
    private long bytes;
    private long instructions;
    private long gotos;
    private long conditionals;
    private long pairs;
    private long crossings;
    private long catches;

    private void measure(CodeAttribute code) {
        methods++;
        bytes += code.codeLength();
        catches += code.exceptionHandlers().size();
        var forward = new ArrayList<Jump>();
        int pc = 0;
        boolean afterIf = false;
        for (var element : code) {
            if (!(element instanceof Instruction ins)) {
                continue;
            }
            instructions++;
            if (ins instanceof BranchInstruction branch) {
                int target = code.labelToBci(branch.target());
                if (target > pc) {
                    forward.add(new Jump(pc, target));
                }
                boolean go = branch.opcode() == Opcode.GOTO || branch.opcode() == Opcode.GOTO_W;
                if (go) {
                    gotos++;
                    if (afterIf) {
                        pairs++;
                    }
                } else {
                    conditionals++;
                }
                afterIf = !go;
            } else {
                afterIf = false;
            }
            pc += ins.sizeInBytes();
        }
        // Count a < c < b < d for forward jumps a -> b and c -> d.
        // Nested edges and edges to a shared join do not cross.
        for (int i = 0; i < forward.size(); i++) {
            int end = forward.get(i).to();
            for (int j = i + 1; j < forward.size() && forward.get(j).from() < end; j++) {
                if (forward.get(j).to() > end) {
                    crossings++;
                }
            }
        }
    }

    public static void main(String[] args) throws IOException {
        if (args.length < 1 || args.length > 2) {
            throw new IllegalArgumentException("CheckLayout.java <app.jar> [class.name.method]");
        }
        var total = new CheckLayout();
        var parser = ClassFile.of();
        try (var jar = new JarFile(args[0])) {
            for (var entry : jar.stream().filter(e -> e.getName().endsWith(".class")).toList()) {
                try (var input = jar.getInputStream(entry)) {
                    var model = parser.parse(input.readAllBytes());
                    String owner = model.thisClass().asInternalName().replace('/', '.');
                    for (var method : model.methods()) {
                        String name = owner + "." + method.methodName().stringValue();
                        if (args.length == 2 && !args[1].equals(name)) {
                            continue;
                        }
                        if (method.code().orElse(null) instanceof CodeAttribute code) {
                            total.measure(code);
                        }
                    }
                }
            }
        }
        if (total.methods == 0) {
            throw new IllegalArgumentException("No matching Code attributes");
        }
        System.out.printf(
            "METHODS=%d CODE_BYTES=%d INSTRUCTIONS=%d GOTO=%d IF=%d IF_GOTO=%d CROSSINGS=%d EH=%d%n",
            total.methods, total.bytes, total.instructions, total.gotos, total.conditionals,
            total.pairs, total.crossings, total.catches);
    }
}
