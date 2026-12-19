import CrestGap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}

def spread (M:ℝ) (s z:Plane):=z.2<s.2 ∧ |z.1-s.1|≤M*(s.2-z.2)
theorem spread_iff :spread M s z↔z.2<s.2 ∧ |tan s z|≤M:=by
  unfold spread tan
  by_cases h:z.2<s.2
  · rw [abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  simp [h]
theorem shape {y:Plane} (hx:spread M s (y+m)) (hm:spread M s m) (hr:r∈Icc 0 1):
    spread M s (r • y+m):=by
  have hh:0≤1-r:=sub_nonneg.mpr hr.2
  have hk:(r • y+m).2<s.2:=by
    change r*y.2+m.2<s.2
    rcases le_total y.2 0 with h|h
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hr.1 h,hm.1]
    have hv:y.2+m.2<s.2:=hx.1
    linarith only [mul_le_of_le_one_left h hr.2,hv]
  refine ⟨hk,?_⟩
  change |r*y.1+m.1-s.1| ≤ M*(s.2-(r*y.2+m.2))
  calc
    _ = |r*(y.1+m.1-s.1)+(1-r)*(m.1-s.1)|:=by congr 1;ring
    _ ≤ r*|y.1+m.1-s.1|+(1-r)*|m.1-s.1|:=by
      simpa only [abs_mul,abs_of_nonneg hr.1,abs_of_nonneg hh] using
        abs_add_le (r*(y.1+m.1-s.1)) ((1-r)*(m.1-s.1))
    _ ≤ r*(M*(s.2-(y.2+m.2)))+(1-r)*(M*(s.2-m.2)):=add_le_add
      (mul_le_mul_of_nonneg_left hx.2 hr.1) (mul_le_mul_of_nonneg_left hm.2 hh)
    _ = _:=by ring

def high (m s x:Plane):=s.2-(x+m).2
def width (m s x:Plane):=(x+m).1-s.1
theorem plot (hs:p.field.eval s=0) (hm:p.field.eval m=0) (hx:spread M s (x+m)):
    ∃ u∈Icc (-M) M, 0<high m s x ∧ width m s x=high m s x*u ∧
      vel (central p m) x= high m s x • vec p s (x+m) u:=by
  obtain ⟨hz,hh⟩:=spread_iff.mp hx
  refine ⟨_,abs_le.mp hh,sub_pos.mpr hz,?_,?_⟩
  · unfold tan high width;rw [mul_div_cancel₀ _ (sub_pos.mpr hz).ne']
  have hw:=centered hm (x+m)
  rw [add_sub_cancel_right,field_eval] at hw
  exact hw.trans (chord hs hz)
end Chambers.Crest