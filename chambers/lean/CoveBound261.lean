import CoveReturn261

/-! Two exponential barriers prevent both escape through
    the edge C = 0 and escape to infinite chart height. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

namespace Fence
variable {L a d r R:ℝ}
def low (L:ℝ) (b:Plane):=room b*Real.exp (-L*b.1)
def top (L:ℝ) (b:Plane):=(1+room b)*Real.exp (L*b.1)
def den (b:Plane):=(1-2*b.1)*(1-b.2)
def num (b:Plane):=b.1*b.2^2*(3*b.1-b.1*b.2*(1-2*b.1))-(1-b.2)
def Box (r R a d L:ℝ):Set Plane:={b | b∈Icc r R ×ˢ Icc 0 1 ∧
    a*den b≤num b*Real.exp (-L*b.1) ∧ (den b+num b)*Real.exp (L*b.1)≤d*den b}
theorem compact:IsCompact (Box r R a d L):=by
  have h:IsCompact (Icc r R ×ˢ Icc (0:ℝ) 1):=isCompact_Icc.prod isCompact_Icc
  have hh:IsClosed {b:Plane | a*den b≤num b*Real.exp (-L*b.1)}:=by
    apply isClosed_le <;> dsimp [den,num] <;> fun_prop
  have hi:IsClosed {b:Plane | (den b+num b)*Real.exp (L*b.1)≤d*den b}:=by
    apply isClosed_le <;> dsimp [den,num] <;> fun_prop
  have ht:IsClosed (Box r R a d L):=h.isClosed.inter (hh.inter hi)
  exact h.of_isClosed_subset ht (fun _ hw=>hw.1)
theorem weigh (h:Square b):den b*room b=num b:=by
  unfold den room K X D edge num
  field_simp [h.den.ne',(sub_pos.mpr h.2.2).ne']
theorem box_iff (hb:Square b):b∈Box r R a d L ↔ b.1∈Icc r R ∧ a≤low L b ∧ top L b≤d:=by
  have hd:0<den b:=mul_pos hb.den (sub_pos.mpr hb.2.2)
  have hh:num b*Real.exp (-L*b.1)=low L b*den b:=by rw [←weigh hb,low];ring
  have hi:(den b+num b)*Real.exp (L*b.1)=top L b*den b:=by rw [←weigh hb,top];ring
  have hu:b.2∈Icc 0 1:=⟨hb.2.1.le,hb.2.2.le⟩
  simp only [Box,mem_ofPred_eq,mem_prod,hu,and_true,hh,hi,mul_le_mul_iff_left₀ hd]
theorem chart (hr:0<r) (hR:R<1/5) (ha:0<a) (h:b∈Box r R a d L):Chart b:=by
  have hx:b.1∈Ioo 0 (1/5):=⟨hr.trans_le h.1.1.1,h.1.1.2.trans_lt hR⟩
  have hz:0<1-2*b.1:=by linarith only [hx.2]
  have hl:0<b.2:=by
    rcases h.1.2.1.eq_or_lt with he|he
    swap;exact he
    have hh:=h.2.1
    simp [den,num,←he] at hh
    linarith only [hh,mul_pos ha hz,Real.exp_pos (-(L*b.1))]
  have hu:b.2<1:=by
    rcases h.1.2.2.eq_or_lt with he|he
    swap;exact he
    have hh:=h.2.2
    have hh':0<3*b.1-b.1*(1-2*b.1):=by nlinarith only [hx.1,sq_nonneg b.1]
    simp [den,num,he] at hh
    exact (hh.not_gt (mul_pos (mul_pos hx.1 hh') (Real.exp_pos _))).elim
  have hb:Square b:=⟨hx,hl,hu⟩
  have hp:=ha.trans_le ((box_iff hb).mp h).2.1
  exact ⟨hb,sub_pos.mp (pos_of_mul_pos_left hp (Real.exp_pos _).le)⟩
end Fence

end Chambers.Sct.Jump.Shoal.Cove
