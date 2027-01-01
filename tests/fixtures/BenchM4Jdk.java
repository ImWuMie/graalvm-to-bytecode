import java.io.File;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Iterator;

public class BenchM4Jdk {
    private static int syncCounter = 0;
    private static final Object LOCK = new Object();

    static class RecordBox {
        private String tag;
        private int weight;

        RecordBox(String tag, int weight) {
            this.tag = tag;
            this.weight = weight;
        }

        public String format() {
            return tag + "#" + weight;
        }

        public String getTag() {
            return tag;
        }

        public int getWeight() {
            return weight;
        }
    }

    public static void main(String[] args) {
        int seed = args.length > 0 ? parsePositiveInt(args[0]) : 7;
        String label = args.length > 1 ? args[1] : "alpha-beta-gamma";

        int listSum = exerciseArrayList(seed);
        int mapSum = exerciseHashMap(seed);
        String strRes = exerciseStringsAndBuilder(label, seed);
        int arrRes = exerciseArraysAndCopy(seed);
        int mathRes = exerciseMathAndSync(seed);
        String factoryRes = exerciseFactoriesAndSys(seed);

        System.out.println("list=" + listSum);
        System.out.println("map=" + mapSum);
        System.out.println("str=" + strRes);
        System.out.println("arr=" + arrRes);
        System.out.println("math=" + mathRes);
        System.out.println("factory=" + factoryRes);
    }

    private static int parsePositiveInt(String s) {
        int acc = 0;
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c >= '0' && c <= '9') {
                acc = acc * 10 + (c - '0');
            }
        }
        return acc == 0 ? 7 : acc;
    }

    private static int exerciseArrayList(int seed) {
        ArrayList<String> list = new ArrayList<>(4);
        for (int i = 0; i < 24; i++) {
            list.add("item_" + ((i + seed) % 13));
        }
        list.add(2, "inserted");
        int total = list.size() * 10;
        Iterator<String> it = list.iterator();
        while (it.hasNext()) {
            String cur = it.next();
            total += cur.length();
        }
        return total;
    }

    private static int exerciseHashMap(int seed) {
        HashMap<String, Integer> map = new HashMap<>(4);
        for (int i = 0; i < 20; i++) {
            map.put("k" + i, Integer.valueOf((i * 3 + seed) ^ 0x5a));
        }
        int sum = map.size();
        for (int i = 0; i < 20; i++) {
            String key = "k" + i;
            if (map.containsKey(key)) {
                Integer v = map.get(key);
                if (v != null) {
                    sum += v.intValue();
                }
            }
        }
        return sum;
    }

    private static String exerciseStringsAndBuilder(String label, int seed) {
        StringBuilder sb = new StringBuilder(16);
        sb.append("S:");
        sb.append(label.substring(0, Math.min(5, label.length())));
        sb.append('|');
        sb.append(label.substring(Math.min(6, label.length())));
        sb.append('|');
        sb.append(label.indexOf("beta"));
        sb.append('|');
        sb.append((long) seed * 1000003L);
        String built = sb.toString();
        boolean eq = built.equals(sb.toString());
        return built + "|eq=" + eq + "|rep=" + label.replace('-', '_');
    }

    private static int exerciseArraysAndCopy(int seed) {
        int[] src = new int[12];
        for (int i = 0; i < src.length; i++) {
            src[i] = (i + 1) * seed;
        }
        int[] dst = new int[12];
        System.arraycopy(src, 2, dst, 1, 8);
        int[] grown = Arrays.copyOf(dst, 16);
        int[] grown2 = Arrays.copyOf(dst, 16);
        boolean eq = Arrays.equals(grown, grown2);
        byte[] b1 = new byte[] { 1, 2, 3, 4, (byte) seed, 6, 7, 8 };
        byte[] b2 = Arrays.copyOf(b1, b1.length);
        boolean beq = Arrays.equals(b1, b2);
        int acc = (eq ? 100 : 0) + (beq ? 50 : 0);
        for (int v : grown) {
            acc += v;
        }
        return acc;
    }

    private static int exerciseMathAndSync(int seed) {
        double v = seed * 0.37 - 5.25;
        int f = (int) Math.floor(v);
        int c = (int) Math.ceil(v);
        int r = (int) Math.rint(v);
        int a = (int) Math.abs(v * 10.0);
        int rot = Integer.rotateLeft(seed * 0x13579, 5) ^ Integer.rotateRight(seed, 3);
        for (int i = 0; i < 6; i++) {
            synchronized (LOCK) {
                syncCounter += i + (seed & 3);
            }
        }
        return f * 17 + c * 13 + r * 7 + a + (rot & 0xff) + syncCounter;
    }

    private static String exerciseFactoriesAndSys(int seed) {
        RecordBox box = new RecordBox("box", seed * 11);
        char[] chars = new char[] { 'g', '2', 'b', '-', 'm', '4' };
        String fromChars = new String(chars, 1, 4);
        File f = new File("dir_" + seed, "file.txt");
        boolean hasOs = System.getProperty("os.name") != null;
        boolean hasTime = System.currentTimeMillis() > 0L;
        boolean hasId = System.identityHashCode(box) != 0;
        return box.format() + "|" + fromChars + "|" + f.getName()
            + "|" + hasOs + "|" + hasTime + "|" + hasId;
    }
}
