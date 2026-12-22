import Lean
import Queens

open Lean

namespace AxiomTests

private def unexpected (dependencies : Array Name) : Array Name :=
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  dependencies.filter fun dep => !(allowed.contains dep)

-- Test-only negative control, outside the library's import graph.
axiom probe : True
theorem indirect : True := probe

run_cmd do
  let rejected := unexpected (← collectAxioms ``indirect)
  unless rejected == #[``probe] do
    throwError "expected to detect the test axiom, found {rejected}"
  let extra := unexpected (← collectAxioms ``Queens.fourQueens)
  unless extra.isEmpty do
    throwError "Queens.fourQueens uses unexpected axioms: {extra}"

#print axioms Queens.fourQueens

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Headline.lower)
  unless extra.isEmpty do
    throwError "Queens.Headline.lower uses unexpected axioms: {extra}"

#print axioms Queens.Headline.lower

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Headline.upper)
  unless extra.isEmpty do
    throwError "Queens.Headline.upper uses unexpected axioms: {extra}"

#print axioms Queens.Headline.upper

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Headline.bounds)
  unless extra.isEmpty do
    throwError "Queens.Headline.bounds uses unexpected axioms: {extra}"

#print axioms Queens.Headline.bounds

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Counts.certificate)
  unless extra.isEmpty do
    throwError "Queens.Counts.certificate uses unexpected axioms: {extra}"

#print axioms Queens.Counts.certificate

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Join168.above_ninth)
  unless extra.isEmpty do
    throwError "Queens.Join168.above_ninth uses unexpected axioms: {extra}"

#print axioms Queens.Join168.above_ninth

run_cmd do
  let extra := unexpected (← collectAxioms ``Queens.Audit168.below_ninth)
  unless extra.isEmpty do
    throwError "Queens.Audit168.below_ninth uses unexpected axioms: {extra}"

#print axioms Queens.Audit168.below_ninth

end AxiomTests
