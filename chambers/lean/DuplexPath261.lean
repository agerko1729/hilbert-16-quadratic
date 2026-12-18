import DuplexWall261

/-! Classify one-direction and three-direction walls of the
strong-upper, weak-lower type. -/
open Set
noncomputable section
namespace Chambers.Duplex
open Chambers.Affine Binest
open Offset (Raw)
variable {f g : Coeff} {p : Raw} {m n u : Plane} {d e : ℝ} {M : Matrix2}

def point (w : Binest.Data) := marks (w,w.right)
def canonical (d : ℝ) (w : Binest.Data) :=
  if 0<d*w.slope then point w else clockX (point w)
theorem normal (h : Tests.Dual p m n) (ht : 0<d*tr p.make m)
    (hw : tr p.make n=0) (he : e≠0) :
    ∃ w : Binest.Data, w.q=p.q ∧ w.Band w.right ∧
      JoinedIn (TraceWall.locus d e) (p.make,m,n) (canonical d w) := by
  have hne := right_ne_zero_of_mul h.offset.ne'
  rcases lt_or_gt_of_ne hne with hg|hg
  · obtain ⟨w,hq,hb,hs,hj⟩ := positive h.mirror (neg_pos.mpr hg)
      (d:=-d) (by rw [Tests.right_trace,neg_mul_neg];exact ht)
      (by rw [Tests.right_trace,hw,neg_zero]) (neg_ne_zero.mpr he)
    have hr := clockX_join hj
    rw [neg_neg,neg_neg,clockX_raw] at hr
    simp only [Tests.right,Tests.X,neg_neg,Prod.mk.eta] at hr
    have hh : ¬0<d*w.slope := by linarith only [hs]
    refine ⟨w,hq,hb,?_⟩
    rw [canonical,ite_eq_right hh]
    exact hr
  obtain ⟨w,hq,hb,hs,hj⟩ := positive h hg ht hw he
  refine ⟨w,hq,hb,?_⟩
  rw [canonical,ite_eq_left hs]
  exact hj

theorem join_points {w v : Binest.Data} (h : w.Band w.right) (h' : v.Band v.right)
    (hh : Binest.Data.Same w v) (hd : d≠0) (he : e≠0) :
    JoinedIn (TraceWall.locus d e) (canonical d w) (canonical d v) := by
  have hf : 0<w.slope ↔ 0<v.slope := by rw [h.valid.sense,h'.valid.sense,hh.1,hh.2]
  have hs : 0<d*w.slope ↔ 0<d*v.slope := by
    have h₁ := h.valid.slope_ne
    have h₂ := h'.valid.slope_ne
    rw [mul_pos_iff,mul_pos_iff]; grind
  unfold canonical point
  by_cases ht : 0<d*w.slope
  · rw [ite_eq_left ht,ite_eq_left (hs.mp ht)]
    exact first_wall h h' hh ht (hs.mp ht) he
  have ht' : ¬0<d*v.slope := mt hs.mpr ht
  rw [ite_eq_right ht,ite_eq_right ht']
  have hy := first_wall h h' hh (d:=-d)
    (by rw [neg_mul,neg_pos];exact lt_of_le_of_ne (le_of_not_gt ht) (mul_ne_zero hd h.valid.slope_ne))
    (by rw [neg_mul,neg_pos];exact lt_of_le_of_ne (le_of_not_gt ht') (mul_ne_zero hd h'.valid.slope_ne))
    (neg_ne_zero.mpr he)
  simpa only [neg_neg] using clockX_join hy

theorem right_hand (h : Tests.At f m) (hi : 0<Network.sense f m)
    (hu : Pushes M u f g) (hd : 0<determinant M) : 0<Network.sense g (act M m+u) := by
  let w : Plane := (1,0)
  let v := act (inv M) w
  have hv : w=act M v := (act_inv M w hd.ne').symm
  have hn : v ≠ 0 := by intro he;rw [he,act_zero] at hv; norm_num [w] at hv
  have hf : Node.Focus (jac f m) := by
    rw [Node.Focus,trace_jac,determinant_jac]
    simpa only [field_trace,field_det] using (good h).2
  have hz : 0<wedge w (act (jac g (act M m+u)) w) := by
    rw [hv,←act_comp (jac g (act M m + u)) M v,hu.derivative,act_comp,act_wedge]
    exact mul_pos hd (pos_of_mul_pos_right (hf.sign hn) hi.le)
  simpa [w,wedge,act,Network.sense] using hz

structure Charted (f : Coeff) (m n : Plane) (d e : ℝ) (w : Binest.Data) : Prop where
  wall : w.Band w.right
  angle : angularTag f=1 ↔ w.q<0
  journey : JoinedIn (TraceWall.locus d e) (f,m,n) (canonical d w)

theorem charted (a : Tests.At f m) (b : Tests.At f n) (hm : m≠n)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ht : 0<d*tr f m) (hw : tr f n=0)
    (hc : 0<Network.sense f m) (he : e≠0) : ∃ w, Charted f m n d e w := by
  obtain ⟨M,u,p,hM,hp,h⟩ := display a b hm hi hl (.inl (right_ne_zero_of_mul ht.ne'))
  have hy := right_hand a hc hp hM
  rw [Network.sense,Chart.Tilt.hand rect_raw] at hy
  have hh := h.resolve_right (fun hh => hy.not_ge hh.lo.le)
  rw [←(hp.eigenvalues m).1] at ht
  rw [←(hp.eigenvalues n).1] at hw
  obtain ⟨w,hq,hb,hj⟩ := normal hh ht hw he
  have hv := hj.source_mem
  change TraceWall.Wall _ _ _ _ _ at hv
  have hx := hv.path hp.inverse (det_inv_pos hM)
  simp only [act_add,inv_act _ _ hp.nonsingular,add_neg_cancel_right] at hx
  refine ⟨w,hb,?_,hx.symm.trans hj⟩
  rw [hq,(Node.Elliptic.direct_tags hp hi hM).2]
  change (if 0<delta p.make then 3 else 1)=(1:ℕ) ↔ p.q<0
  have hv : delta p.make=(1-p.q)^2*(p.B^2+4*(1-p.q)*p.C) := by
    simp [delta,Binary.delta,Raw.make];ring
  rw [hv]
  rcases hh.range with hh|hh
  · have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-p.q)) hh.2.le
    simp [hn.not_gt,hh.1]
  have hj := sub_pos.mpr hh.2.1
  have hC := hh.2.2
  have hn : 0<(1-p.q)^2*(p.B^2+4*(1-p.q)*p.C) := by positivity
  simp [hn,hh.1.not_gt]
end Chambers.Duplex