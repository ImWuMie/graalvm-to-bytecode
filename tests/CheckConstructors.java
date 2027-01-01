// Run with a JDK 24+ that supports the input classfile version.
// This checks symbolic references that the JVM may resolve only upon use.
// No class in the target JAR is initialized and its main method is never run.
import java.lang.classfile.ClassFile;
import java.lang.classfile.Opcode;
import java.lang.classfile.instruction.InvokeInstruction;
import java.lang.classfile.instruction.NewObjectInstruction;
import java.lang.invoke.MethodType;
import java.lang.reflect.Modifier;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.jar.JarFile;

public final class CheckConstructors {
    private record Ref(String owner, String descriptor) {}

    private final Map<Class<?>, Map<String, Integer>> constructors = new HashMap<>();
    private final Set<Ref> references = new HashSet<>();
    private final Set<Ref> invalid = new HashSet<>();
    private final Set<String> badAllocations = new TreeSet<>();
    private int allocations;
    private int calls;

    private static Map<String, Integer> signatures(Class<?> type) {
        var descriptors = new HashMap<String, Integer>();
        for (var ctor : type.getDeclaredConstructors()) {
            var method = MethodType.methodType(void.class, ctor.getParameterTypes());
            descriptors.put(method.descriptorString(), ctor.getModifiers());
        }
        return descriptors;
    }

    private static boolean samePackage(Class<?> a, Class<?> b) {
        return a.getClassLoader() == b.getClassLoader()
            && a.getPackageName().equals(b.getPackageName());
    }

    private static boolean accessible(Class<?> caller, Class<?> type) {
        return samePackage(caller, type) || (Modifier.isPublic(type.getModifiers())
            && type.getModule().isExported(type.getPackageName(), caller.getModule()));
    }

    private boolean canCall(Class<?> caller, String method, Ref ref) {
        try {
            var owner = Class.forName(ref.owner(), false, caller.getClassLoader());
            if (!accessible(caller, owner)) {
                return false;
            }
            var flags = constructors.computeIfAbsent(owner, CheckConstructors::signatures)
                .get(ref.descriptor());
            if (flags == null) {
                return false;
            }
            if (Modifier.isPublic(flags)) {
                return true;
            }
            if (Modifier.isPrivate(flags)) {
                return caller.isNestmateOf(owner);
            }
            if (samePackage(caller, owner)) {
                return true;
            }
            return Modifier.isProtected(flags) && method.equals("<init>")
                && owner == caller.getSuperclass();
        } catch (ClassNotFoundException | LinkageError ex) {
            return false;
        }
    }

    private void checkAllocation(
            ClassLoader loader, Class<?> caller, NewObjectInstruction allocation) {
        allocations++;
        var name = allocation.className().asInternalName().replace('/', '.');
        try {
            var type = Class.forName(name, false, loader);
            if (!accessible(caller, type) || type.isInterface()
                    || Modifier.isAbstract(type.getModifiers())) {
                badAllocations.add(name);
            }
        } catch (ClassNotFoundException | LinkageError ex) {
            badAllocations.add(name);
        }
    }

    private void checkCall(Class<?> caller, String method, InvokeInstruction call) {
        calls++;
        var ref = new Ref(
            call.owner().asInternalName().replace('/', '.'),
            call.type().stringValue()
        );
        references.add(ref);
        if ((call.opcode() != Opcode.INVOKESPECIAL || !canCall(caller, method, ref))
                && invalid.add(ref)) {
            System.err.printf("%s.%s -> %s.<init>%s%n",
                caller.getName(), method, ref.owner(), ref.descriptor());
        }
    }

    private void check(Path path) throws Exception {
        var urls = new URL[] { path.toUri().toURL() };
        try (var jar = new JarFile(path.toFile());
             var loader = new URLClassLoader(urls, ClassLoader.getPlatformClassLoader())) {
            var parser = ClassFile.of();
            for (var entry : jar.stream().filter(e -> e.getName().endsWith(".class")).toList()) {
                if (entry.getName().equals("module-info.class")) {
                    continue;
                }
                byte[] bytes;
                try (var in = jar.getInputStream(entry)) {
                    bytes = in.readAllBytes();
                }
                var model = parser.parse(bytes);
                var name = model.thisClass().asInternalName().replace('/', '.');
                var caller = Class.forName(name, false, loader);
                for (var method : model.methods()) {
                    var code = method.code();
                    if (code.isEmpty()) {
                        continue;
                    }
                    for (var ins : code.get()) {
                        if (ins instanceof NewObjectInstruction allocation) {
                            checkAllocation(loader, caller, allocation);
                        } else if (ins instanceof InvokeInstruction call
                                && call.name().equalsString("<init>")) {
                            checkCall(caller, method.methodName().stringValue(), call);
                        }
                    }
                }
            }
        }
        for (var name : badAllocations) {
            System.err.println("Invalid new " + name);
        }
        System.out.printf(
            "%s NEW=%d CTOR_CALLS=%d UNIQUE_CTORS=%d FAILED_CTORS=%d FAILED_NEW_TYPES=%d%n",
            path, allocations, calls, references.size(), invalid.size(), badAllocations.size());
    }

    public static void main(String[] args) throws Exception {
        if (args.length == 0) {
            throw new IllegalArgumentException("Expected one or more JAR files");
        }
        boolean failed = false;
        for (String file : args) {
            var audit = new CheckConstructors();
            audit.check(Path.of(file));
            failed |= !audit.invalid.isEmpty() || !audit.badAllocations.isEmpty();
        }
        if (failed) {
            System.exit(1);
        }
    }
}
