import QuayArrival261
import SctJumpClose261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Chambers.Affine Rock.Marina
variable {L:Matrix2} {q B C:ℝ}
def lifted (q B C:ℝ) (L:Matrix2):=(Rock.Marina.raw q B C L).make
theorem lift_cont:Continuous (lifted q B C):=by
  apply continuous_pi
  intro i
  fin_cases i <;>simp [lifted,Rock.Marina.raw,Rock.loose,Offset.Raw.make,poly,vel,hom] <;>fun_prop

def trans (f:Coeff):= - reflect f
open Sct.Jump (F)
theorem site_info {R:Offset.Raw} (w:(Tests.chart R).Roots):
    ContinuousAt Sct.Jump.site R.make ∧ Sct.Jump.site R.make=code w.params:=
  ⟨Sct.Jump.site_cont (g:=R.make) w,Sct.Jump.read (g:=R.make) w⟩
theorem positive_N {R:Offset.Raw} (w:(Tests.chart R).Roots) (hn:w.change.scale<0):R.B<0 ∧ 0<R.N:=by
  have hb:R.B<0:=neg_of_mul_neg_left (inv_lt_zero.mp hn) w.hs.le
  have hp:(1+2*R.q)*R.g=R.B*w.s*w.r:=w.prod
  refine ⟨hb,?_⟩
  unfold Offset.Raw.N
  rw [mul_assoc,hp]
  exact mul_pos_of_neg_of_neg hb (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb w.hs) w.hr)
theorem negative_join {R:Offset.Raw} (hn:0<R.N) (hb:R.B<0) (hj:JoinedIn U f R.make):
    JoinedIn U (trans f) (F (Sct.Jump.site R.make)):=by
  obtain ⟨u⟩:=Tests.roots hn
  have hu:u.change.scale<0:=inv_lt_zero.mpr (mul_neg_of_neg_of_pos hb u.hs)
  have hw:JoinedIn U (reflect f) (-(model u.params)):=
    (Ascend.reflected_path _ hj).trans (Ascend.reversed_model u hu hj.target_mem)
  have hh:=flipped_path _ hw
  rw [neg_neg] at hh
  rw [(site_info u).2];exact hh


end Chambers.Quay
