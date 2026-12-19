import CorkRail261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
def C₀ (a:Sheet):=1-a.u
def X (a:Sheet):=a.q*(a.v-a.u)
def J (a:Sheet):= -a.u-1-a.q*(1-a.w)
def W₀ (a:Sheet):= -a.u*(a.w-a.u)/(1-a.u)
def index (a:Sheet):=J a+X a
def stableNode (a:Sheet):=0< index a ∧ 4*W₀ a*X a<(index a)^2
variable {a:Sheet} (h:a.Side)
include h
theorem cp:0<C₀ a:=sub_pos.mpr (h.un.trans one_pos)
theorem xp:0<X a:=mul_pos h.good.1.1 (sub_pos.mpr h.good.sorted.1)
theorem iw:W₀ a*C₀ a= -a.u*(a.w-a.u):=div_mul_cancel₀ _ (cp h).ne'
theorem val:(A a+a.u)*a.P= -index a:=by
  have he:=equal h
  unfold index J X P B at *;linear_combination he
theorem itr:tr (a.F 0) (point a.u)*(-a.u)=C₀ a*index a:=by
  have he:=a.tr_point 0 h.un.ne
  unfold atTrace B at he
  unfold C₀ index J X;linear_combination -he
theorem idet:det (a.F 0) (point a.u)*a.u^2=C₀ a^2*W₀ a*X a:=by
  have he:=a.det_at (by simp [poles]) h.un.ne 0
  have hm:=iw h;unfold slope at he;unfold C₀ X at *
  linear_combination a.u*he - (1-a.u)*a.q*(a.v-a.u)*hm
theorem damping:0< index a ↔ A a+a.u<0:=by
  constructor
  · intro hh;exact neg_of_mul_neg_left ((val h).trans_lt (neg_neg_of_pos hh)) h.good.leading.le
  intro hh
  linarith only [mul_neg_of_neg_of_pos hh h.good.leading,val h]
theorem node:stableNode a ↔ A a+a.u<0 ∧ 4*det (a.F 0) (point a.u)<tr (a.F 0) (point a.u)^2:=by
  unfold stableNode
  rw [damping h]
  have he:(tr (a.F 0) (point a.u)^2-4*det (a.F 0) (point a.u))*a.u^2=(index a^2-4*W₀ a*X a)*C₀ a^2:=by
    linear_combination (-a.u*tr (a.F 0) (point a.u)+C₀ a*index a)*itr h - 4*idet h
  have h₁:=sq_pos_of_ne_zero h.un.ne;have h₂:=sq_pos_of_pos (cp h)
  constructor
  · rintro ⟨hh,ht⟩;exact ⟨hh,sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ mul_pos (sub_pos.mpr ht) h₂) h₁.le)⟩
  rintro ⟨hh,ht⟩;exact ⟨hh,sub_pos.mp (pos_of_mul_pos_left (he ▸ mul_pos (sub_pos.mpr ht) h₁) h₂.le)⟩
theorem saddle (t:ℝ):det (a.F t) (point a.v)<0:=by
  have he:=a.det_at (by simp [poles]) h.split.1.ne t
  have hp:0<a.slope a.v:=by
    rw [show a.slope a.v=(a.v-1)*(a.v-a.u)*(a.v-a.w) by simp [slope,mul_assoc]]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr (h.split.1.trans one_pos)) (sub_pos.mpr h.good.sorted.1)) (sub_neg.mpr h.good.sorted.2.1)
  exact neg_of_mul_pos_left ((mul_pos h.good.1.1 hp).trans_eq he.symm) h.split.1.le
theorem uniqueFocus (hh:stableNode a):Lagoon.IsolatedF (a.F 0):=by
  intro p hp hn
  have hz:=h.good.root hp
  rw [←(a.read hp).2] at hn ⊢
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with hz|hz|hz|hz
  · exact (hn (by simp [hz,point])).elim
  · rw [hz];exact ((node h).mp hh).2
  · rw [hz];linarith only [saddle h 0,sq_nonneg (tr (a.F 0) (point a.v))]
  rw [hz];linarith only [h.determinant,sq_nonneg (tr (a.F 0) (point a.w))]
theorem mid (hu:A a+a.u<0) (hv:0≤A a+a.v):0<a.sign ∧ safe a:=by
  have hh:=mul_nonneg hv h.good.leading.le
  have hm:=mul_nonpos_of_nonpos_of_nonneg hu.le hv
  have hd:0<D a:=by
    unfold D;exact add_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.split.2.1 h.un) h.split.1)
      (mul_pos (high h) (sq_pos_of_pos (pos h)))
  have hp:0<L a:=by unfold L;linarith only [h.good.1.2]
  exact ⟨h.north (by linarith only [hh,equal h]),.inr (.inr ((mul_nonpos_of_nonneg_of_nonpos (rate h).1.le hm).trans_lt (mul_pos hp hd)))⟩
theorem warmNode (hh:stableNode a) (hv:0≤A a+a.v):a.WarmSplit:=by
  obtain ⟨hj,hs⟩:=mid h ((damping h).mp hh.1) hv
  exact ⟨h,hj,shallow h hs,.inl ((uniqueFocus h hh).uniform (h.good.hl _) (h.good.simple _) (a.mark _).1)⟩
end Sheet.Bow
end Chambers.Sct.Inlet
