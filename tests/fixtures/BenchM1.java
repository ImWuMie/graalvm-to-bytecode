public class BenchM1 {
    private static int seed = 7;
    private static final String HEADER = "G2B-M1";

    private int accumulator;
    private int factor;

    public BenchM1(int initial, int factor) {
        this.accumulator = initial;
        this.factor = factor;
    }

    public int step(int x) {
        int v = (x * this.factor) ^ seed;
        if ((v & 1) == 0) {
            this.accumulator += v / 2;
        } else {
            this.accumulator -= (v % 5);
        }
        return this.accumulator;
    }

    public int getAccumulator() {
        return this.accumulator;
    }

    public static int computeSeries(int count, int base) {
        BenchM1 state = new BenchM1(base, 3);
        int[] buf = new int[count];
        for (int i = 0; i < count; i++) {
            buf[i] = state.step(i + 1);
        }
        int total = 0;
        for (int i = 0; i < buf.length; i++) {
            total += buf[i];
        }
        seed += 1;
        return total + state.getAccumulator();
    }

    public static int parseOrDefault(String[] args, int index, int fallback) {
        if (args.length <= index) {
            return fallback;
        }
        String s = args[index];
        int result = 0;
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c >= '0' && c <= '9') {
                result = result * 10 + (c - '0');
            }
        }
        return result;
    }

    public static void main(String[] args) {
        int n = parseOrDefault(args, 0, 8);
        int base = parseOrDefault(args, 1, 10);
        int r1 = computeSeries(n, base);
        int r2 = computeSeries(n + 2, base + 5);
        System.out.println(HEADER + " n=" + n + " base=" + base
            + " r1=" + r1 + " r2=" + r2 + " seed=" + seed);
    }
}
