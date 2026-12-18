import HighCut261
import PoleConnection261

/-! A one-way line through the upper affine source cuts off
the outgoing saddle at negative ordinate. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
open Chambers.Affine Wheel
variable (a : Data)

def rad := -a.W
def slack := (a.k*a.B-(a.k-1)*a.A)*a.rad-a.m
def face := Wheel.side (-1) (a.rad*a.A) (-(a.rad+a.A))

structure Wall : Prop where
  pos : 0 < a.rad
  gap : a.k*a.h < a.slack

theorem face_motion (p : Space) (he : a.face p = 0) :
    a.face (compact a.F p) = (p.2-a.A*p.1.2)*
      ((a.slack-a.k*a.h)*p.2 - (a.slack*a.rad+a.k*a.h*a.B)*p.1.2) := by
  unfold face Wheel.side at he ⊢
  have hh : p.1.1 = a.rad*a.A*p.1.2-(a.rad+a.A)*p.2 := by linarith only [he]
  unfold compact hom;dsimp only;rw [hh]
  simp [F,rect,P,E,C,Q,H,slack,rad];ring

theorem face_R (h : a.Good) (hw : a.Wall) : a.face (a.R,1) < 0 := by
  unfold face Wheel.side
  change (-1)*a.B+a.rad*a.A*a.R.2 + (-(a.rad+a.A))*1 < 0
  linarith only [mul_neg_of_pos_of_neg (mul_pos hw.pos h.A) (a.ytR h),hw.pos,h.A,h.B]

theorem face_side (h : a.Good) (hw : a.Wall)
    {K : Set Plane} {S₀ : Set Space} (hc : Candidate a.F a.R K S₀) :
    ∀ q ∈ S₀, q.1.2 < 0 ∧ a.face q < 0 := by
  have hy (q : Space) (hq : q ∈ S₀) : q.1.2 < 0 :=
    neg_of_mul_pos_right (hc.same a.rectangular h.k (by rw [id6];norm_num) _ hq) (a.ytR h).le
  have hk := mul_pos (zero_lt_one.trans h.k) h.h
  have hs := hk.trans hw.gap
  have hl := add_pos (mul_pos hs hw.pos) (mul_pos hk h.B)
  have hv (q : Space) (hq : q ∈ S₀) (he : a.face q = 0) : 0 < a.face (compact a.F q) := by
    rw [a.face_motion _ he]
    have hz := (hc.disk hq).2
    have ht := hy _ hq
    exact mul_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg h.A ht).trans_le hz))
      (sub_pos.mpr ((mul_neg_of_pos_of_neg hl ht).trans_le (mul_nonneg (sub_nonneg.mpr hw.gap.le) hz)))
  have he := hc.cross (a:=-1) (by norm_num) hv
  exact fun q hq => ⟨hy q hq,neg_of_mul_pos_right (he _ hq) (a.face_R h hw).le⟩

theorem no_start (h : a.Good) (hw : a.Wall) (q : Plane) (hy : q.2 < 0)
    (hs : a.face (q,0) < 0) (ha : ang a.F q = 0) (ht : radial a.F (q,0) < 0) : False := by
  obtain ⟨he,hv⟩ := Tilt.oblique a.rectangular ha hy.ne
  rw [hv] at ht
  have hx : q.1 < 0 := neg_of_mul_neg_right ht (by unfold Affine.sq;positivity)
  have hn : a.rad*a.A*q.2 < q.1 := by unfold face Wheel.side at hs;dsimp only at hs;linarith only [hs]
  have ht := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h.k) (sub_pos.mpr hn)) hx
  have hb := mul_pos (mul_pos (zero_lt_one.trans h.k) (mul_pos h.B hw.pos)) (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hn) hy))
  have hj := mul_pos ((mul_pos (zero_lt_one.trans h.k) h.h).trans hw.gap) (mul_pos_of_neg_of_neg hx hy)
  have hk := mul_pos (mul_pos (mul_pos (mul_pos (zero_lt_one.trans h.k) h.A) h.B) h.h) (sq_pos_of_neg hy)
  change (1-a.k)*q.1^2-a.m*q.1*q.2-a.C*q.2^2 = 0 at he
  unfold C H at he
  unfold slack at hj
  unfold rad at ht hb hj
  linarith only [he,ht,hb,hj,hk]

theorem wall_network (h : a.Good) (hw : a.Wall)
    {N : Network a.F} (hp : N.Pivot a.R)
    (hs : ∀ q ∈ N.support, q.1.2 < 0 ∧ a.face q < 0) : False := by
  have hu (v : Space) (hv : v ∈ N.knots) : v.2 = 0 := by
    have hh := N.isSaddle hv
    rcases hh.2.2 with ⟨hw,ht⟩|⟨hw,_⟩
    · exact (ht.not_ge (a.branch h (finite_zero hw.ne' hh.2.1).2).1.le).elim
    exact hw
  obtain ⟨q,hq,hq',_⟩ := Gain.meets hp (Gain.sided a.rectangular (by rw [id6];norm_num) h.k)
  rcases hq with hq|⟨⟨i,j⟩,y,z,e,t,rfl⟩
  · exact hq'.ne' (hu _ hq)
  have hh : j = 0 := hu _ e.left
  subst j
  have ht := (Network.pole_radial e rfl (hu _ e.right) (e.orbit.height_pos hq')).1
  have hv := hs _ (N.knot_mem e.left)
  exact a.no_start h hw i hv.1 hv.2 (Equator.data (N.isSaddle e.left)).2.2.1 ht

end Chambers.Chart.Pair.Data
