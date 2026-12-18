import BinestCost261
import BinestCarry261
import ReciprocalMark261

/-! One step on the trace wall. The trapping disk is
transported with the homology fixing the active pair. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel

theorem Circle.positive {f : Coeff} {p q : Plane} {K : Set Plane}
    (h : Circle f p K) (hr : Chart.Rect f) (he : f 6 ≠ 0) (hp : 0 < p.2)
    (hq : q ∈ Disk p K) : 0 < q.2 := by
  obtain ⟨v,hv,r,hr',rfl⟩ := hq
  obtain ⟨z,T,hz,hh⟩ := Lift.of_periodic h.orbit
  have hu := lift_eq hh
  obtain ⟨s,rfl⟩ := hu.symm ▸ hv
  have hb := Chart.Gain.orbit_mark hr he hz (hu.symm ▸ h.around) s
  have h₀ : 0 < (affine (z s)).2 := div_pos (pos_of_mul_pos_right hb hp.le) (hz.interior s)
  rcases hr'.1.eq_or_lt with rfl|hr''
  · simpa
  change 0 < p.2 + r*((affine (z s)).2-p.2)
  linarith only [mul_pos hr'' h₀,mul_nonneg (sub_nonneg.mpr hr'.2) hp.le]

namespace Data
variable {w : Data} {r : ℝ}

theorem upright {g : Coeff} (h : Pushes (w.frame r) (w.delta0 r) w.wall g)
    (hr : 0 < r) (hu : w.Roots) : 0 < (jac g w.a).1.2 := by
  have ht := h.derivative w.a
  have he : act (w.frame r) w.a+w.delta0 r = w.a := w.stretch_a r hu.A.ne'
  rw [he] at ht
  have hz := congrArg (fun A : Matrix2 => A.1.2) ht
  have hv : (jac g w.a).1.2*r = w.a.2 := by
    simpa [compose,act,frame,jac,wall,form,Chart.rect,mul_comm] using hz
  exact pos_of_mul_pos_left (hv.symm ▸ (w.sides hu).1) hr.le

theorem Band.step (h : w.Band w.right) (hq : 0 < w.q) (hr : 1 ≤ r)
    (hs : r*w.fall ≤ w.rise) (he : (r-1)^2*w.cost r ≤ 4*r^2*w.B*w.Y) :
    (w.slide r).Band (w.slide r).right := by
  let v := w.slide r
  have hh := h.valid.slide hq hr
  have hu := h.valid.roots
  have hv := hh.roots
  have ht : v.fall ≤ v.rise := by rwa [slide_fall,slide_rise]
  rcases ht.eq_or_lt with ht|ht
  · exact aligned hh ht.symm
  have hs' : w.fall < w.rise := by
    rw [slide_fall,slide_rise] at ht
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hr) hu.falling.le]
  have h₀ := hu.active hs'
  have h₁ := hv.active ht
  have hr' := zero_lt_one.trans_le hr
  let M := w.frame r
  let u := w.delta0 r
  let g := change M u w.wall
  have hm : Pushes M u w.wall g := change_spec _ _ _ ((w.frame_det r).trans_ne hr'.ne')
  have ha : act M w.a+u = w.a := w.stretch_a r hu.A.ne'
  have hx : act M w.x+u = w.x := w.stretch_x r hu.X.ne'
  have hd : tr g w.a < 0 := by rw [←ha,(hm.eigenvalues _).1];exact h₀
  rcases h.l with hi|⟨K,hK,hp⟩
  · exact (h₀.ne ((field_trace _ _).symm.trans hi)).elim
  have hc : Circle w.wall w.a K := ⟨hK,hp,(w.poles hu _).1⟩
  let G := place M u '' K
  have hG : Circle g w.a G := ha ▸ hc.push hm
  have hw (p : Plane) (hp : w.stretch r p ∈ Disk w.a G) : 0 < p.2 := by
    have ht : p ∈ Disk w.a K := disk_push hm (by rw [ha];exact hp)
    exact hc.positive (w.rectangular _) one_ne_zero (w.sides hu).1 ht
  refine ⟨hh,?_,hv.right_present⟩
  apply hG.carry (mul_pos_of_neg_of_neg hd h₁) (v.poles hv _).1 (v.indices hv _).1 (v.simple hv _) (v.inf hh).1
  · intro q hq' hvel
    obtain ⟨p,hp⟩ := surj_frame hm q
    have hP : 0 < q.2 := by rw [hp,show act M p+u = w.stretch r p from rfl,stretch_y];exact hw p (by rw [hp] at hq';exact hq')
    rcases v.all hv hvel with rfl|rfl|rfl|rfl
    · rfl
    · apply hG.sole hq'
      change vel g w.x = 0
      rw [←hx];exact (frame_zeros hm w.x).mpr (w.poles hu _).2.2.1
    · exact ((v.sides hv).2.not_ge hP.le).elim
    exact ((div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hv.Y).not_ge hP.le).elim
  intro q hq'
  obtain ⟨p,rfl⟩ := surj_frame hm q
  have hy := hw p hq'
  have hneg : handed g w.a < 0 := mul_neg_of_neg_of_pos hd (upright hm hr' hu)
  apply mul_nonneg_of_nonpos_of_nonpos hneg.le
  rw [hm.forward]
  have hrot : 0 ≤ wedge (vel v.wall (w.stretch r p)) (act M (vel w.wall p)) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hr' (sq_pos_of_pos hy))
    rw [rotation _ _ _ hq.ne']
    have hh' := h.valid.shape.resolve_left (fun hn => hq.not_gt hn.1)
    exact mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hr))
      (quad_nonneg hr hu.B hu.Y (hu.expensive hq hh'.2 hr') he hy.le _ _)
  change wedge (act M (vel w.wall p)) (vel v.wall (w.stretch r p)) ≤ 0
  unfold wedge at hrot ⊢
  linarith only [hrot]

end Data
end Chambers.Binest
