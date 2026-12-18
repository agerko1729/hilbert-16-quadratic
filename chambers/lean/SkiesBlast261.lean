import SkiesShift261

/-! Scalar parameters for the tilt from the two small
central roots toward a nonfocal eastern mark. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Skies.TiltStep
variable (w : Data) (t u i : ℝ)
def cap := (w.A/t^2)^2+w.k*(w.A/t^2-w.B)*(w.A/t^2-w.C)
def fee := min (w.excess/t^3) (w.cap t)
def blast := weave w.k (w.A/t^2*u^2) w.B w.C w.v (w.fee t*u^2)
def bent := w.blast t 1
def westArg : Par := ((w.k,w.v/w.A,w.excess/w.A^2),(t,1,0))
def eastArg : Par := ((w.k,w.A/t^2*u^2/w.v,w.fee t*u^2/w.v^2),(i,(w.k+1)/2,w.fee t*u^2/w.v^2))
def PassW (S : Set Plane) := ∀x∈S,x≠w.p →
  0<actual (w.westArg t) (t+1) (w.B/(-w.A)) (w.C/(-w.A)) (x.1/(-w.A)) ((-w.A)*x.2) 1
def PassR := Favor (w.eastArg t u i) (w.B/w.v) (w.C/w.v)
theorem blast_fee : (w.blast t u).excess=w.fee t*u^2 := weave_excess _ _ _ _ _ _
theorem bent_fee : (w.bent t).excess=w.fee t := by simp [bent,blast_fee]
theorem bent_A : (w.bent t).A=w.A/t^2 := by simp [bent,blast,weave]
theorem Wcap : (w.bent t).Wlimit=w.cap t := by
  unfold Wlimit;rw [bent_A];unfold bent blast weave cap;ring
theorem Wone : w.cap 1=w.Wlimit := by unfold Wlimit cap;ring
theorem start_bent (hw : w.d≤0) : w.bent 1=w := by
  rw [w.Wtrace,sub_nonpos] at hw
  simp [bent,blast,fee,Wone,min_eq_left hw,w.weave_id]
theorem end_blast (ht : t≠0) : w.blast t t=w.shade (w.fee t*t^2) := by
  unfold blast;rw [div_mul_cancel₀ _ (pow_ne_zero _ ht)]
  have he := (w.shade (w.fee t*t^2)).weave_id
  rw [w.shade_val] at he
  exact he
theorem smooth_bent (ht : t≠0) : Smooth w.bent t := by
  have h₂ := pow_ne_zero 2 ht
  have h₃ := pow_ne_zero 3 ht
  constructor <;> dsimp [bent,blast,weave,fee,cap] <;> fun_prop (disch := assumption)

namespace Roots
variable {w t u i} (h : w.Roots)
include h
theorem pos_fee (hx : 0<w.excess) (ht : 0<t) (hb : w.B<w.A/t^2) : 0<w.fee t :=
  lt_min (div_pos hx (pow_pos ht _)) (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos h.posK (sub_pos.mpr hb)) (sub_pos.mpr (h.hB.trans hb))))
theorem price (hx : 0<w.excess) (ht : 1≤t) : w.fee t*t^2≤w.excess := by
  have hp := zero_lt_one.trans_le ht
  have hu := mul_le_mul_of_nonneg_right (min_le_left (w.excess/t^3) (w.cap t)) (sq_nonneg t)
  rw [show w.excess/t^3*t^2=w.excess/t by field_simp] at hu
  exact hu.trans (div_le_self hx.le ht)
theorem blast_root (hb : w.B<w.A/t^2) (hu : 1≤u) : (w.blast t u).Roots := by
  refine ⟨h.k,?_,h.hB,h.hC,h.v⟩
  exact hb.trans_le (le_mul_of_one_le_right (h.posB.trans hb).le (one_le_pow₀ hu))
theorem blast_trace (hx : 0<w.excess) (ht : 1≤t) (hb : w.B<w.A/t^2)
    (hd : 0<w.U₂ w.v) (hu : u∈Icc 1 t) : 0<(w.blast t u).U₂ (w.blast t u).v := by
  rw [Etrace,blast_fee];rw [Etrace,sub_pos] at hd
  apply sub_pos.mpr
  apply LT.lt.trans_le' hd
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_lt_one.trans_le hu.1).le hu.2 _)
    (h.pos_fee hx (zero_lt_one.trans_le ht) hb).le).trans (h.price hx ht)
theorem cap_decay (ht : 1≤t) (hb : w.B<w.A/t^2) : w.cap t*t^3≤w.Wlimit := by
  have hp := zero_lt_one.trans_le ht
  have hs : 0<t^2 := sq_pos_of_pos hp
  have hh (x : ℝ) (hx : 0≤x) : w.A-t^2*x≤w.A-x :=
    sub_le_sub_left (le_mul_of_one_le_left hx (one_le_pow₀ ht)) w.A
  have hd : 0≤w.A-t^2*w.C := by linarith only [(lt_div_iff₀ hs).mp (h.hB.trans hb)]
  have he := mul_le_mul (hh w.B h.posB.le) (hh w.C h.hC.le) hd (sub_pos.mpr h.hA).le
  have hw : w.cap t*t^4≤w.Wlimit := by
    rw [show w.cap t*t^4=w.A^2+w.k*((w.A-t^2*w.B)*(w.A-t^2*w.C)) by unfold cap;field_simp]
    unfold Wlimit;linarith only [mul_le_mul_of_nonneg_left he h.posK.le]
  have hg : 0≤w.cap t := add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h.posK.le
    (sub_pos.mpr hb).le) (sub_pos.mpr (h.hB.trans hb)).le)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num)) hg).trans hw
end Roots
end Chambers.Trine.Data