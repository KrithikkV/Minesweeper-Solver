import java.util.*;

public class ContradictionBacktracking {
    
    //labels
    public static final int SAFE = 0;
    public static final int MINE = 1;
    public static final int HIDDEN = 2;
    
    //neighbouring directions
    private static final int[][] dir = {
        {-1,-1}, {-1,0}, {-1,1},{ 0,-1}, 
        { 0,1},{ 1,-1}, {1,0}, { 1,1}
    };

    //stores the surrounding hidden around an open clue.
    private static class Clue{
        int needed;
        List<Integer> hidden = new ArrayList<>();
    }

    private final char[][] board; // records grid as characters
    private final int rows; // stores dimension of grid.
    private final int cols;
    private final int remainingMines;

    //solvers working list.
    private final List<int[]> hidden = new ArrayList<>();  // frontier '?' cells
    private final List<Clue> clues = new ArrayList<>();    // active numbered cells
    private final List<List<Integer>> hiddenClues = new ArrayList<>();  // which clues touch each hidden
    private final List<int[]> unconstrained = new ArrayList<>();     // '?' cells touching no number

    public ContradictionBacktracking(char[][] board, int remainingMines) {
        this.board = board;
        this.rows = board.length;
        this.cols = board[0].length;
        this.remainingMines = remainingMines;
        buildProblem();
    }

    //converts board into list of hidden and math equations.
    private void buildProblem() {
     //initially marks all cells as -1
    int[][] hiddenId = new int[rows][cols];
        for (int r = 0; r < hiddenId.length; r++) {
          for (int c = 0; c < hiddenId[r].length; c++) {
               hiddenId[r][c] = -1;
            }
        } 

        //search for open clues
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                char ch = board[r][c];
                if (ch < '0' || ch > '8') continue;

                int flagged = 0;
                Clue clue = new Clue();

                for (int [] d : dir) {
                    int nr = r + d[0], nc = c + d[1];
                    //conditions to check arrayindexoutofbound.
                    if (nr < 0 || nr >= rows || nc < 0 || nc >= cols) continue;
                    if (board[nr][nc] == 'F') {
                        flagged++;
                    } else if (board[nr][nc] == '?') {
                        if (hiddenId[nr][nc] == -1) {
                            hiddenId[nr][nc] = hidden.size();
                            hidden.add(new int[]{nr, nc});
                            hiddenClues.add(new ArrayList<>());
                        }
                        clue.hidden.add(hiddenId[nr][nc]);
                    }
                }

                clue.needed = (ch - '0') - flagged;
                if (!clue.hidden.isEmpty()) {
                    int clueIndex = clues.size();
                    clues.add(clue);
                    for (int v : clue.hidden) hiddenClues.get(v).add(clueIndex);
                } else if (clue.needed != 0) {
                    throw new IllegalArgumentException("Inconsistent board at (" + r + "," + c + ")");
                }
            }
        }

        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                if (board[r][c] == '?' && hiddenId[r][c] == -1) {
                    unconstrained.add(new int[]{r, c});
                }
            }
        }
    }

    public Map<String, Integer> solveTurn() {
        Map<String, Integer> results = new LinkedHashMap<>();

        int n = hidden.size();
        int unc = unconstrained.size();
        int minMines = (remainingMines >= 0) ? Math.max(0, remainingMines - unc) : 0;
        int maxMines = (remainingMines >= 0) ? Math.min(n, remainingMines) : n;

        int[] assign = new int[n]; // -1 = unset, 0 = safe, 1 = mine
        Arrays.fill(assign, -1);

        for (int i = 0; i < n; i++) {
            assign[i] = 1;
            boolean canBeMine = canSolve(assign, 1, minMines, maxMines);

            assign[i] = 0;
            boolean canBeSafe = canSolve(assign, 0, minMines, maxMines);

            assign[i] = -1;

            int[] pos = hidden.get(i);
            String key = pos[0] + "," + pos[1];

            if (!canBeMine && canBeSafe)      results.put(key, SAFE);
            else if (canBeMine && !canBeSafe) results.put(key, MINE);
            else if (canBeMine && canBeSafe)  results.put(key, HIDDEN);
            else throw new IllegalStateException("No valid solution at (" + key + ")");
        }

        return results;
    }

    // Backtracking feasibility check using MRV ordering
    private boolean canSolve(int[] assign, int minesSoFar, int minMines, int maxMines) {
        int[] rem = new int[clues.size()];
        int[] free = new int[clues.size()];

        // Make sure every clue is still satisfiable
        for (int i = 0; i < clues.size(); i++) {
            Clue clue = clues.get(i);
            int placed = 0, open = 0;
            for (int v : clue.hidden) {
                if (assign[v] == 1) placed++;
                else if (assign[v] == -1) open++;
            }
            int needed = clue.needed - placed;
            if (needed < 0 || needed > open) return false;
            rem[i] = needed;
            free[i] = open;
        }

        int unassigned = 0;
        for (int a : assign) if (a == -1) unassigned++;

        if (minesSoFar > maxMines || minesSoFar + unassigned < minMines) return false;
        if (unassigned == 0) return true;

        int next = pickNextVar(assign, rem, free);

        assign[next] = 1;
        if (canSolve(assign, minesSoFar + 1, minMines, maxMines)) {
            assign[next] = -1;
            return true;
        }

        assign[next] = 0;
        boolean ok = canSolve(assign, minesSoFar, minMines, maxMines);
        assign[next] = -1;
        return ok;
    }

    // MRV: pick the unassigned cell belonging to the tightest clue (lowest nCr)
    private int pickNextVar(int[] assign, int[] rem, int[] free) {
        int bestVar = -1, bestDegree = -1;
        long bestWays = Long.MAX_VALUE;

        for (int v = 0; v < hidden.size(); v++) {
            if (assign[v] != -1) continue;

            long minWays = Long.MAX_VALUE;
            for (int ci : hiddenClues.get(v)) {
                minWays = Math.min(minWays, nCr(free[ci], rem[ci]));
            }

            int degree = hiddenClues.get(v).size();
            if (minWays < bestWays || (minWays == bestWays && degree > bestDegree)) {
                bestWays = minWays;
                bestDegree = degree;
                bestVar = v;
            }
        }
        return bestVar;
    }
   //combination function
    private static long nCr(int n, int r) {
        if (r < 0 || r > n) return 0;
        r = Math.min(r, n - r);
        long res = 1;
        for (int i = 1; i <= r; i++) res = res * (n - r + i) / i;
        return res;
    }
   
    //fallback guesser.
    public int[] chooseLowestRiskGuess() {
        double bestRisk = Double.POSITIVE_INFINITY;
        int[] bestCell = null;

        for (int v = 0; v < hidden.size(); v++) {
            double maxRisk = 0.0;
            for (int ci : hiddenClues.get(v)) {
                Clue clue = clues.get(ci);
                maxRisk = Math.max(maxRisk, (double) clue.needed / clue.hidden.size());
            }
            if (maxRisk < bestRisk) {
                bestRisk = maxRisk;
                bestCell = hidden.get(v);
            }
        }

        if (!unconstrained.isEmpty() && remainingMines >= 0) {
            double globalRisk = (double) remainingMines / (unconstrained.size() + hidden.size());
            if (globalRisk < bestRisk) bestCell = unconstrained.get(0);
        }
        return bestCell;
    }
}
