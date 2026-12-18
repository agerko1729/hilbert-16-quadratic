import HyperMotion261

/-! Agreement of the four signs in the quartic chart suffices
for connectedness of the vacant opposite-stability fields. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper.Data
variable {w z : Data} {t : ℝ}

structure Match (w z : Data) : Prop where
  k : 0 < (w.k-1)*(z.k-1)
  x : 0 < w.x*z.x
  y : 0 < w.y*z.y
  a : 0 < w.a*z.a

theorem Match.prod (h : Match w z) : 0 < (w.x*w.y)*(z.x*z.y) := by
  rw [mul_mul_mul_comm]; exact mul_pos h.x h.y

theorem same_sign {a b : ℝ} (hs : 0 < a*b) (ht : t ∈ Icc 0 1) : 0 < a*mix a b t := by
  unfold mix
  nlinarith only [mix_pos (mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')) hs ht]

theorem Match.line (h : Match w z) (ht : t ∈ Icc 0 1) : Match w (interp w z t) := by
  refine ⟨?_,same_sign h.x ht,same_sign h.y ht,same_sign h.a ht⟩
  change 0 < (w.k-1)*(mix w.k z.k t-1)
  rw [show mix w.k z.k t-1 = mix (w.k-1) (z.k-1) t by unfold mix; ring]
  exact same_sign h.k ht

theorem Match.shape (h : Match w z) (hw : Shape w) (hz : Shape z) (ht : t ∈ Icc 0 1) :
    Shape (interp w z t).mid := by
  let v := interp w z t
  have hv := h.line ht
  have hp (hh : w.x*w.y < 0) : v.x*v.y < 0 := neg_of_mul_pos_right hv.prod hh.le
  have ho : v.x*v.y < 0 ∨ v.y < v.x := by
    by_cases h' : w.x*w.y < 0
    · exact .inl (hp h')
    right
    have hx := hw.order.resolve_left h'
    have hy := hz.order.resolve_left (pos_of_mul_pos_right h.prod (le_of_not_gt h')).not_gt
    change mix w.y z.y t < mix w.x z.x t
    unfold mix
    linarith only [mix_pos (sub_pos.mpr hx) (sub_pos.mpr hy) ht]
  have hn : v.y ≠ v.x := by
    rcases ho with hh|hh
    · intro he; rw [he] at hh; exact hh.not_ge (mul_self_nonneg _)
    exact hh.ne
  have hs : Setup v := ⟨mix_pos hw.hk hz.hk ht,right_ne_zero_of_mul hv.x.ne',
    right_ne_zero_of_mul hv.y.ne',hn,right_ne_zero_of_mul hv.a.ne'⟩
  apply hs.middle ho
  rcases hw.side with hh|hh
  · exact .inl (sub_neg.mp (neg_of_mul_pos_right hv.k (sub_nonpos.mpr hh.1.le)))
  exact .inr ⟨sub_pos.mp (pos_of_mul_pos_right hv.k (sub_nonneg.mpr hh.1.le)),hp hh.2.1⟩

theorem Match.path (h : Match w z) (hw : Shape w) (hz : Shape z) :
    JoinedIn U w.chosen z.chosen := by
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) : ContinuousData (fun t => (interp w z t).mid) t := by
    have hm : ContinuousData (interp w z) t := by constructor <;> unfold interp mix <;> fun_prop
    exact hm.mid (sub_ne_zero.mp (right_ne_zero_of_mul (h.line ht).k.ne'))
  have hj := travel (W:=fun t => (interp w z t).mid) (fun t ht => h.shape hw hz ht) hc
  have h₁ : interp w z 0 = w := by simp [interp,mix]
  have h₂ : interp w z 1 = z := by simp [interp,mix]
  rw [h₁,h₂] at hj
  exact hw.join_mid.trans (hj.trans hz.join_mid.symm)

end Chambers.Duet.Hyper.Data

namespace Chambers.Duet.Hyper
open Chambers.Chart Data

theorem connect {f g : Coeff} {p q u v : Plane} (h : Pair f p q) (h' : Pair g u v)
    (hf : f ∈ U) (hg : g ∈ U) (he : Wheel.NoOrbit f) (he' : Wheel.NoOrbit g)
    (hc : Form f) (hc' : Form g) (hk : 0 < (f 3-1)*(g 3-1)) (ha : 0 < f 6*g 6)
    (hx : 0 < p.1*u.1) (hy : 0 < q.1*v.1) : JoinedIn U f g := by
  have hu := left_ne_zero_of_mul ha.ne'
  have hv := right_ne_zero_of_mul ha.ne'
  have hm : Match (data f p q) (data g u v) := ⟨hk,hx,hy,ha⟩
  exact (chosen_join h hf he hc hu).trans ((hm.path (extract h hf hc hu) (extract h' hg hc' hv)).trans
    (chosen_join h' hg he' hc' hv).symm)

end Chambers.Duet.Hyper
