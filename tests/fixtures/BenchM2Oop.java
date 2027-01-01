import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

public class BenchM2Oop {
    enum Mode {
        ADD(1),
        MUL(2),
        MIX(3);

        final int code;

        Mode(int code) {
            this.code = code;
        }
    }

    interface Scorer {
        int score(int x);
        String label();
    }

    static abstract class BaseScorer implements Scorer {
        protected int bias;

        BaseScorer(int bias) {
            this.bias = bias;
        }

        public int adjust(int v) {
            return v + this.bias;
        }
    }

    static class LinearScorer extends BaseScorer {
        private int slope;

        LinearScorer(int slope, int bias) {
            super(bias);
            this.slope = slope;
        }

        @Override
        public int score(int x) {
            return adjust(x * this.slope);
        }

        @Override
        public String label() {
            return "linear";
        }
    }

    static class QuadScorer extends BaseScorer {
        private int divisor;

        QuadScorer(int divisor, int bias) {
            super(bias);
            this.divisor = divisor;
        }

        @Override
        public int score(int x) {
            return adjust((x * x) / this.divisor);
        }

        @Override
        public String label() {
            return "quad";
        }
    }

    private static final int[] WEIGHTS = new int[] { 3, 5, 7, 11, 13 };
    private static final Map<String, Integer> PRESETS = new HashMap<>();
    private static final List<String> TAGS = new ArrayList<>();

    static {
        PRESETS.put("alpha", 17);
        PRESETS.put("beta", 29);
        TAGS.add("fast");
        TAGS.add("safe");
    }

    public static int safeEval(Scorer scorer, int x) {
        try {
            int val = scorer.score(x);
            if (scorer instanceof QuadScorer) {
                QuadScorer q = (QuadScorer) scorer;
                val += q.adjust(2);
            }
            return val;
        } catch (ArithmeticException ex) {
            return -999;
        }
    }

    public static double blend(int a, int b, double scale) {
        double da = (double) a * scale;
        double db = (double) b / (scale + 1.5);
        return da + db;
    }

    public static int parseArg(String[] args, int idx, int def) {
        if (args.length <= idx) {
            return def;
        }
        String s = args[idx];
        int sign = 1;
        int i = 0;
        if (s.length() > 0 && s.charAt(0) == '-') {
            sign = -1;
            i = 1;
        }
        int v = 0;
        for (; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c >= '0' && c <= '9') {
                v = v * 10 + (c - '0');
            }
        }
        return v * sign;
    }

    public static void main(String[] args) {
        int x = parseArg(args, 0, 6);
        int div = parseArg(args, 1, 2);
        Scorer s1 = new LinearScorer(4, 5);
        Scorer s2 = new QuadScorer(div, 3);
        int r1 = safeEval(s1, x);
        int r2 = safeEval(s2, x);
        int wsum = 0;
        for (int i = 0; i < WEIGHTS.length; i++) {
            wsum += WEIGHTS[i] * (i + 1);
        }
        Mode m = (x & 1) == 0 ? Mode.ADD : Mode.MUL;
        int preset = PRESETS.getOrDefault(args.length > 2 ? args[2] : "alpha", 0);
        double blended = blend(r1, r2, 0.5);
        int blendedInt = (int) Math.round(blended * 10.0);
        System.out.println(
            "M2 " + s1.label() + "=" + r1
            + " " + s2.label() + "=" + r2
            + " w=" + wsum
            + " mode=" + m.code
            + " preset=" + preset
            + " tags=" + TAGS.size()
            + " blend10=" + blendedInt
        );
    }
}
