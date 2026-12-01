import RepeatedDosing.Geometric
import RepeatedDosing.Bolus
import RepeatedDosing.Infusion
import RepeatedDosing.MichaelisMenten
import RepeatedDosing.Axioms
import RepeatedDosing.Witnesses

/-!
# repeated-dosing-lean

Root module: imports every file of the library, so `import RepeatedDosing` brings in all of it
(this also checks that the files can be imported together).
The definitions and theorems live in the namespace `RepeatedDosing`; the non-vacuity witnesses
live in `RepeatedDosing.Witnesses`.
-/
