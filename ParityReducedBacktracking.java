import java.util.*;

class Constraint {
    int[] var_id;
    int mines;
    Constraint(int[] vars, int target) {
        this.var_id = vars;
        this.mines = target;
    }
}

class Parity {
    BitSet vars;
    int rhs;

    Parity(BitSet vars, int rhs) {
        this.vars = vars;
        this.rhs = rhs;
    }
}

public class ParityReducedBacktracking {

    public static final int SAFE = 0;
    public static final int MINE = 1;
    public static final int UNKNOWN = 2;

    static final int[] DR = {-1, -1, -1, 0, 0, 1, 1, 1};
    static final int[] DC = {-1, 0, 1, -1, 1, -1, 0, 1};

    char[][] board;
    int rows, cols, remainingMines;

    public ParityReducedBacktracking(char[][] board, int remainingMines) {
        if (board == null || board.length == 0 || board[0] == null || board[0].length == 0) {
            throw new IllegalArgumentException("Invalid board.");
        }
        this.rows = board.length;
        this.cols = board[0].length;
        for (int i = 0; i < rows; i++) {
            if (board[i] == null || board[i].length != cols) {
                throw new IllegalArgumentException("Invalid board dimensions.");
            }
        }
        if (remainingMines < 0) {
            throw new IllegalArgumentException("Invalid remaining mine count.");
        }
        this.board = board;
        this.remainingMines = remainingMines;
    }
    
    int[][] cellId;
    ArrayList<int[]> coordinates = new ArrayList<>();
    ArrayList<int[]> u_cells = new ArrayList<>();
    int numVar;

    ArrayList<Constraint> constraints = new ArrayList<>();
    ArrayList<Parity> p_eqn = new ArrayList<>();

    int rank;
    boolean inconsistent;

    int[] deg;

    ArrayList<int[]> answers = new ArrayList<>();

    void buildVariables() {
        coordinates.clear();
        u_cells.clear();
        numVar = 0;
        boolean[][] f_cells = new boolean[rows][cols];
        cellId = new int[rows][cols];
        for (int r = 0; r < rows; r++) {
            Arrays.fill(cellId[r], -1);
        }
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                if (board[r][c] >= '0' && board[r][c] <= '8') {
                    for (int i = 0; i < 8; i++) {
                        int nr = r + DR[i];
                        int nc = c + DC[i];
                        if (nr < 0 || nr >= rows || nc < 0 || nc >= cols) {
                            continue;
                        }
                        if(board[nr][nc]=='?'){
                            f_cells[nr][nc] = true;

                        }
                    }
                }
            }
        }
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                if (f_cells[r][c]) {
                    cellId[r][c] = numVar++;
                    coordinates.add(new int[]{r, c});
                }
                else if (board[r][c] == '?') {
                    u_cells.add(new int[]{r, c});
                }
            }
        }

    }

    void buildConstraints() {
        constraints.clear();
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                if (board[r][c] >= '0' && board[r][c] <= '8') {
                    ArrayList<Integer> var_id = new ArrayList<>();
                    int mines = board[r][c] - '0';
                    for (int i = 0; i < 8; i++) {
                        int nr = r + DR[i];
                        int nc = c + DC[i];
                        if (nr < 0 || nr >= rows || nc < 0 || nc >= cols) {
                            continue;
                        }
                        if (board[nr][nc] == 'F') {
                            mines--;
                        } else if (cellId[nr][nc] != -1) {
                            var_id.add(cellId[nr][nc]);
                        }
                    }
                    int[] vars = new int[var_id.size()];
                    for (int i = 0; i < var_id.size(); i++) {
                        vars[i] = var_id.get(i);
                    }
                    constraints.add(new Constraint(vars, mines));
                }
            }
        }
    }

    void buildParityMatrix() {
        p_eqn.clear();
        for (int i = 0; i < constraints.size(); i++) {
            Constraint con = constraints.get(i);
            BitSet bits = new BitSet(numVar);
            for (int j = 0; j < con.var_id.length; j++) {
                int id = con.var_id[j];
                bits.flip(id);
            }
            p_eqn.add(new Parity(bits, con.mines % 2));
        }
    }

    void reduceParityMatrix() {
        rank = 0;
        inconsistent = false;
        int total = p_eqn.size();
        for (int col = 0; col < numVar; col++) {
            int p = -1;
            for (int row = rank; row < total; row++) {
                if (p_eqn.get(row).vars.get(col)) {
                    p = row;
                    break;
                }
            }
            if (p == -1) {
                continue;
            }
            Parity temp = p_eqn.get(rank);
            p_eqn.set(rank, p_eqn.get(p));
            p_eqn.set(p, temp);
            for (int row = 0; row < total; row++) {
                if (row != rank && p_eqn.get(row).vars.get(col)) {
                    p_eqn.get(row).vars.xor(p_eqn.get(rank).vars);
                    p_eqn.get(row).rhs ^= p_eqn.get(rank).rhs;
                }
            }
            rank++;
        }
        for (int row = 0; row < total; row++) {
            if (p_eqn.get(row).vars.isEmpty() && p_eqn.get(row).rhs == 1) {
                inconsistent = true;
                return;
            }
        }
    }

    boolean propagateParity(int[] assignment) {
        boolean changed;
        do {
            changed = false;
            for (int i = 0; i < p_eqn.size(); i++) {
                Parity eq = p_eqn.get(i);
                int val = eq.rhs;
                int count = 0;
                int last = -1;
                for (int j = 0; j < numVar; j++) {
                    if (eq.vars.get(j)) {
                        if (assignment[j] == UNKNOWN) {
                            count++;
                            last = j;
                        } else {
                            val ^= assignment[j];
                        }
                    }
                }
                if (count == 0 && val != 0) {
                    return false;
                }
                if (count == 1) {
                    assignment[last] = val;
                    changed = true;
                }
            }
        } while (changed);
        return true;
    }

    void calculateVariableDegrees() {
        deg = new int[numVar];
        for (int i = 0; i < constraints.size(); i++) {
            Constraint con = constraints.get(i);
            for (int j = 0; j < con.var_id.length; j++) {
                deg[con.var_id[j]]++;
            }
        }
    }

    boolean isValidConstraint(int[] assignment) {
        for (int i = 0; i < constraints.size(); i++) {
            Constraint con = constraints.get(i);
            int mines = 0;
            int unknown = 0;
            for (int j = 0; j < con.var_id.length; j++) {
                int id = con.var_id[j];
                if (assignment[id] == MINE) {
                    mines++;
                } else if (assignment[id] == UNKNOWN) {
                    unknown++;
                }
            }
            if (mines > con.mines || mines + unknown < con.mines) {
                return false;
            }
        }
        return true;
    }

    boolean checkGlobalMineBounds(int[] assignment) {
        int mines = 0;
        int unknown = u_cells.size();
        for (int i = 0; i < numVar; i++) {
            if (assignment[i] == MINE) {
                mines++;
            } else if (assignment[i] == UNKNOWN) {
                unknown++;
            }
        }
        int N = remainingMines - mines;
        if (N < 0 || N > unknown) {
            return false;
        }
        return true;
    }

    boolean validateCompleteAssignment(int[] assignment) {
        if (!isValidConstraint(assignment)) {
            return false;
        }
        int mines = 0;
        for (int i = 0; i < numVar; i++) {
            if (assignment[i] == MINE) {
                mines++;
            } else if (assignment[i] == UNKNOWN) {
                return false;
            }
        }
        int N = remainingMines - mines;
        if (N < 0 || N > u_cells.size()) {
            return false;
        }
        return true;
    }

    int selectNextVariable(int[] assignment) {
        int best = -1;
        int max = -1;
        for (int i = 0; i < numVar; i++) {
            if (assignment[i] == UNKNOWN && deg[i] > max) {
                max = deg[i];
                best = i;
            }
        }
        return best;
    }

    void backtrack(int[] assignment) {
        int[] temp = assignment.clone();
        if (!propagateParity(temp)) {
            return;
        }
        if (!isValidConstraint(temp) || !checkGlobalMineBounds(temp)) {
            return;
        }
        int id = selectNextVariable(temp);
        if (id == -1) {
            if (validateCompleteAssignment(temp)) {
                answers.add(temp.clone());
            }
            return;
        }
        temp[id] = SAFE;
        backtrack(temp);
        temp[id] = MINE;
        backtrack(temp);
    }

    public Map<String, Integer> solveTurn() {
        buildVariables();
        buildConstraints();
        buildParityMatrix();
        reduceParityMatrix();
        calculateVariableDegrees();

        answers.clear();
        Map<String, Integer> result = new HashMap<>();

        for (int i = 0; i < coordinates.size(); i++) {
            int[] pos = coordinates.get(i);
            result.put(pos[0] + "," + pos[1], UNKNOWN);
        }
        for (int i = 0; i < u_cells.size(); i++) {
            int[] pos = u_cells.get(i);
            result.put(pos[0] + "," + pos[1], UNKNOWN);
        }
        if (inconsistent) {
            return result;
        }

        int[] a = new int[numVar];
        Arrays.fill(a, UNKNOWN);
        backtrack(a);

        if (answers.isEmpty()) {
            return result;
        }
        for (int i = 0; i < numVar; i++) {
            int val = answers.get(0)[i];

            for (int j = 1; j < answers.size(); j++) {
                if (answers.get(j)[i] != val) {
                    val = UNKNOWN;
                    break;
                }
            }
            int[] pos = coordinates.get(i);
            result.put(pos[0] + "," + pos[1], val);
        }
        for (int i = 0; i < u_cells.size(); i++) {
            int val = -1;
            for (int j = 0; j < answers.size(); j++) {
                int mines = 0;
                for (int k = 0; k < numVar; k++) {
                    if (answers.get(j)[k] == MINE) {
                        mines++;
                    }
                }
                int needed = remainingMines - mines;
                int curr = UNKNOWN;
                if (needed == 0) {
                    curr = SAFE; 
                }
                else if (needed == u_cells.size()) {
                    curr = MINE;
                }
                if (val == -1) {
                    val = curr; 
                }
                else if (val != curr) {
                    val = UNKNOWN;
                    break;
                }
            }
            int[] pos = u_cells.get(i);
            result.put(pos[0] + "," + pos[1], val);
        }
        return result;
    }

    public int[] chooseLowestRiskGuess() {
        if (!u_cells.isEmpty()) {
            return u_cells.get(0);
        }
        int best = -1;
        int min = Integer.MAX_VALUE;
        for (int i = 0; i < numVar; i++) {
            if (deg[i] < min) {
                min = deg[i];
                best = i;
            }
        }
        if (best == -1) {
            return null;
        }
        return coordinates.get(best);
    }
}
