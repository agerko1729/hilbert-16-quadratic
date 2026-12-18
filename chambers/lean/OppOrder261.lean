
import OppConcrete261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form)
open FourCycles (DoubleParams)
open FourCycles.Focus.General (mode D4_formula Quad factor twist phase gain multiplier)

def osc (A w : ℝ) : Quad :=
  let r := (10/29)/A
  let k := -w/A
  ⟨19/20,(-9*r/10-1)/k,(-r^2/20+r+(make A w).C)/k^2,0,1,-r/k⟩

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local macro "osc_test" : tactic =>
  `(tactic| (norm_num [mode,FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,
    FourCycles.Focus.General.original,FourCycles.Focus.General.frame,FourCycles.Focus.General.back,
    FourCycles.Focus.General.R,FourCycles.Focus.General.K,FourCycles.Confinement.freq,
    field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy,form,g,mark,
    osc,make,plus,minus,large,Real.sqrt_div]))

theorem plus_mode : mode (field (form plus)) (mark plus plus.K) = osc (29/40) (127/50) := by osc_test

theorem plus_first : Hopf.first (form plus) (mark plus plus.K) = 0 := by
  rw [Hopf.first,plus_mode,D4_formula]
  norm_num [osc,make]

theorem plus_second : Hopf.second (form plus) (mark plus plus.K) < 0 := by
  rw [(Hopf.higher_formula plus_first).1,plus_mode]
  norm_num [factor,twist,phase,osc,make]

theorem minus_mode : mode (field (form minus)) (mark minus minus.K) = osc (29/40) (253/100) := by osc_test

theorem minus_first : Hopf.first (form minus) (mark minus minus.K) = 0 := by
  rw [Hopf.first,minus_mode,D4_formula]
  norm_num [osc,make]

theorem minus_second : Hopf.second (form minus) (mark minus minus.K) < 0 := by
  rw [(Hopf.higher_formula minus_first).1,minus_mode]
  norm_num [factor,twist,phase,osc,make]

theorem large_mode : mode (field (form large)) (mark large large.K) = osc (21/29) (253/100) := by osc_test

theorem large_first : Hopf.first (form large) (mark large large.K) = 0 := by
  rw [Hopf.first,large_mode,D4_formula]
  norm_num [osc,make]

theorem large_second : Hopf.second (form large) (mark large large.K) = 0 := by
  rw [(Hopf.higher_formula large_first).1,large_mode]
  norm_num [factor,twist,phase,osc,make]

theorem large_third : Hopf.third (form large) (mark large large.K) < 0 := by
  rw [(Hopf.higher_formula large_first).2,large_mode]
  norm_num [factor,twist,gain,phase,multiplier,osc,make]

end Chambers.Opposite
