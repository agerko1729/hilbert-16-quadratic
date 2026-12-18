import OppBox261
import Unfold261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form Raw)
open FourCycles (DoubleParams)

def make (A w : ℝ) : DoubleParams :=
  let q : ℝ := 19/20
  let t : ℝ := 10/29
  let C := (w^2*(1/(A+1)-q)-A*t+(1-q)*t^2)/A^2
  let u := 2*A*C+(w^2+t^2)/A-t
  ⟨q,C,-A,u,t-q*t^2-C*A^2+u*A⟩

def plus := make (29/40) (127/50)
def minus := make (29/40) (253/100)
def large := make (21/29) (253/100)

set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
local macro "box_test" : tactic =>
  `(tactic|
    (refine ⟨⟨⟨⟨?_⟩,?_,?_⟩,⟨⟨?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
     all_goals norm_num [plus,minus,large,make,cubic,b,d,e,g,cage,mark,Fence.Data.drift,
       Fence.Data.A,Fence.Data.B,Fence.Data.C,Fence.Data.D,other,det,form,Fraction.a,Fraction.c,
       DoubleParams.chart,DoubleParams.b,DoubleParams.L,DoubleParams.U,DoubleParams.V,
       DoubleParams.k,DoubleParams.R,DoubleParams.opposite,FourCycles.Perko.Chart.R,
       FourCycles.Perko.Chart.field,FourCycles.Poly.eval]))

theorem plus_box : Box plus := by box_test
theorem minus_box : Box minus := by box_test
theorem large_box : Box large := by box_test

end Chambers.Opposite
