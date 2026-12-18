import SkiesBlast261

/-! Inward rotation along the finite tilt. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Skies.TiltStep
open Chambers.Skies
def PassL (w : Data) (t : ℝ) := w.d=0 ∨ ∃K,Binest.Circle w.f w.p K ∧ w.PassW t (Binest.Disk w.p K)

namespace Roots
variable {w : Data} {t u i : ℝ} (h : w.Roots)
include h
theorem tilt_alpha {r : Par} (hk : TiltStep.k r=w.k) (hp : 0<TiltStep.p r)
    (hf : 0<TiltStep.F r) (hl : 1≤l r) (hm : 0≤TiltStep.m r) : 0<alpha r := by
  have hr := zero_lt_one.trans_le hl
  have he := hk.symm ▸ h.posK
  refine apos _ (add_pos (mul_pos he hp) hf) ?_ hr
  exact add_pos (mul_pos he (mul_pos (sq_pos_of_pos hr) hp))
    (mul_pos hr (add_pos_of_pos_of_nonneg hf (mul_nonneg (sub_nonneg.mpr hl) hm)))

theorem blast_step (ht : 1≤t) (hb : w.B<w.A/t^2) (hx : 0<w.excess) (hd : 0<w.U₂ w.v)
    (hu : 1≤u) (hi : 1 < i) (hv : i*u≤t) (hr : w.PassR t u i) (ha : (w.blast t u).Active) :
    (w.blast t (i*u)).Right := by
  have he := (le_mul_of_one_le_left (zero_lt_one.trans_le hu).le hi.le)
  have ht' := zero_lt_one.trans_le ht
  have hu' := zero_lt_one.trans_le hu
  have hf := h.pos_fee hx ht' hb
  let r := w.eastArg t u i
  have hp : 0<TiltStep.p r := div_pos (mul_pos (div_pos h.posA (sq_pos_of_pos ht')) (sq_pos_of_pos hu')) h.v
  have hF : 0<TiltStep.F r := div_pos (mul_pos hf (sq_pos_of_pos hu')) (sq_pos_of_pos h.v)
  have hc := h.tilt_alpha (r:=r) rfl hp hF hi.le hF.le
  refine east_shift (r:=r) (b:=w.B/w.v) (c:=w.C/w.v) (h.blast_root hb hu) (h.blast_root hb (hu.trans he)) ha
    (h.blast_trace hx ht hb hd ⟨hu,he.trans hv⟩) (h.blast_trace hx ht hb hd ⟨hu.trans he,hv⟩) ?_ ?_ hi hc hr
  · refine ⟨h.v.ne',rfl,?_,?_,?_,?_,?_⟩ <;> try rw [blast_fee]
    all_goals try dsimp [blast,weave,r,eastArg,TiltStep.p,TiltStep.F]
    all_goals field_simp [h.v.ne']
  refine ⟨h.v.ne',rfl,?_,?_,?_,?_,?_⟩ <;> try rw [blast_fee]
  all_goals try dsimp [blast,weave,r,eastArg,pn,Fn,TiltStep.p,TiltStep.F,TiltStep.m,l,TiltStep.L]
  all_goals field_simp [h.v.ne'] <;> ring

theorem blast_west (ht : 1<t) (hb : w.B<w.A/t^2) (hx : 0<w.excess) (hr : w.PassL t) :
    (w.bent t).Left := by
  have hv : (w.bent t).Roots := h.blast_root hb le_rfl
  rcases le_or_gt (w.cap t) (w.excess/t^3) with hc|hc
  · apply hv.weak_west
    rw [Wtrace,bent_fee,Wcap,fee,min_eq_right hc,sub_self]
  have ht' := zero_lt_one.trans ht
  have hf : (w.bent t).excess=w.excess/t^3 := by rw [bent_fee,fee,min_eq_left hc.le]
  have he : (w.bent t).d<0 := by rw [Wtrace,hf,Wcap];exact sub_neg.mpr hc
  have hd : w.d<0 := by
    rw [Wtrace,sub_neg]
    exact ((div_lt_iff₀ (pow_pos ht' _)).mp hc).trans_le (h.cap_decay ht.le hb)
  obtain ⟨K,hK,hh⟩ := hr.resolve_left hd.ne
  let r := w.westArg t
  have ha := h.tilt_alpha (r:=r) rfl (div_pos h.v h.posA) (div_pos hx (sq_pos_of_pos h.posA)) ht.le le_rfl
  refine west_shift (r:=r) (b:=w.B/(-w.A)) (c:=w.C/(-w.A)) (n:=t+1) h hv hK hd he ?_ ?_ ht ha hh
  · refine ⟨neg_ne_zero.mpr h.posA.ne',rfl,?_,?_,?_,?_,?_⟩
    all_goals try dsimp [r,westArg,TiltStep.p,TiltStep.F]
    all_goals field_simp [h.posA.ne'] <;> ring
  refine ⟨neg_ne_zero.mpr hv.posA.ne',rfl,?_,?_,?_,?_,?_⟩ <;> try rw [hf]
  all_goals try dsimp [bent,blast,weave,r,westArg,pn,Fn,TiltStep.p,TiltStep.F,TiltStep.m,l,TiltStep.L]
  all_goals field_simp [h.posA.ne'] <;> ring

end Roots
end Chambers.Trine.Data