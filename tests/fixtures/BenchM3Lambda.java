import java.util.function.IntBinaryOperator;
import java.util.function.IntUnaryOperator;

public class BenchM3Lambda {
    public static int applyTwice(IntUnaryOperator op, int value) {
        return op.applyAsInt(op.applyAsInt(value));
    }

    public static int fold(int[] data, int init, IntBinaryOperator reducer) {
        int acc = init;
        for (int i = 0; i < data.length; i++) {
            acc = reducer.applyAsInt(acc, data[i]);
        }
        return acc;
    }

    public static int bitStats(int n) {
        int bc = Integer.bitCount(n);
        int lz = Integer.numberOfLeadingZeros(n);
        int tz = Integer.numberOfTrailingZeros(n);
        int rev = Integer.reverseBytes(n);
        return bc * 1000 + lz * 100 + tz * 10 + (rev & 0xff);
    }

    public static int parseArg(String[] args, int idx, int def) {
        if (args.length <= idx) {
            return def;
        }
        String s = args[idx];
        int v = 0;
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c >= '0' && c <= '9') {
                v = v * 10 + (c - '0');
            }
        }
        return v;
    }

    public static void main(String[] args) {
        int seed = parseArg(args, 0, 12);
        int bonus = parseArg(args, 1, 5);

        IntUnaryOperator stateless = v -> v * 2 + 1;
        IntUnaryOperator capturing = v -> v + bonus;
        int a = applyTwice(stateless, seed);
        int b = applyTwice(capturing, a);

        int[] src = new int[] { seed, bonus, a, b };
        int[] dst = new int[4];
        System.arraycopy(src, 0, dst, 0, 4);

        int folded = fold(dst, 1, (acc, x) -> acc + (x ^ bonus));
        int bits = bitStats(seed * 257 + bonus);
        System.out.println("M3 a=" + a + " b=" + b + " fold=" + folded + " bits=" + bits);
    }
}
