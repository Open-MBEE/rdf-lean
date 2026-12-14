import LeanRDFFuzz.Mutate

/-!
# Minimization

A failing case is shrunk by delta debugging (Zeller and Hildebrandt's `ddmin`): first by lines,
which are statements in every generated format, then by tokens, then by characters, keeping
each smaller input on which the test still fails the same way. The test is given by the caller:
the same oracle with the same outcome pair. A budget bounds the number of tests, since each may
run oxilite.
-/

namespace LeanRDF.Fuzz.Minimize

/-- `ddmin` over units: remove chunks while `test` holds on what is left. -/
partial def ddmin (xs : Array String) (join : Array String → String) (test : String → IO Bool)
    (n : Nat) (budget : IO.Ref Nat) : IO (Array String) := do
  if xs.size < 2 then return xs
  let chunk := (xs.size + n - 1) / n
  for i in [0:n] do
    let lo := i * chunk
    let hi := min xs.size (lo + chunk)
    if lo ≥ hi then continue
    let comp := xs.extract 0 lo ++ xs.extract hi xs.size
    if (← budget.get) == 0 then return xs
    budget.modify (· - 1)
    if ← test (join comp) then return ← ddmin comp join test (max (n - 1) 2) budget
  if n ≥ xs.size then return xs
  ddmin xs join test (min (2 * n) xs.size) budget

-- @tg: implements:: [[openspec:differential-testing#Minimized regression corpus]]
/-- Minimize a failing input by lines, then tokens, then characters, with at most `budget`
tests. The input itself must fail. -/
def minimize (input : String) (test : String → IO Bool) (budget : Nat := 400) : IO String := do
  let b ← IO.mkRef budget
  let byLines ← ddmin (input.splitOn "\n").toArray (fun xs => "\n".intercalate xs.toList) test 2 b
  let s := "\n".intercalate byLines.toList
  let byTokens ← ddmin (Mutate.tokens s).toArray (fun xs => String.join xs.toList) test 2 b
  let s := String.join byTokens.toList
  let byChars ← ddmin (s.toList.map (·.toString)).toArray (fun xs => String.join xs.toList) test 2 b
  return String.join byChars.toList

end LeanRDF.Fuzz.Minimize
