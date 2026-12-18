import RimPeak261
/-! The two graphs of a bounded radial rim above a marked
ordinate. The choice at the marked ordinate is fixed by the
orientation of the abscissa. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable {B : Face} {f : Coeff} {K : Set Plane} {p q : Plane} {b t A w d e : ℝ}

def part (B : Face) (K : Set Plane) (b e : ℝ) :=
  {p ∈ rim K | 0 ≤ B.X p ∧ 0 ≤ e*(b*B.X p-B.Y p)}

theorem compactPart (h : Guard f K) : IsCompact (B.part K b e) :=
  h.compact_rim.inter_right ((isClosed_le continuous_const B.cont_x).inter
    (isClosed_le continuous_const (continuous_const.mul ((continuous_const.mul B.cont_x).sub B.cont_y))))

theorem seam (h : Guard f K) (he : e≠0) (hp : p ∈ B.part K b e)
    (hx : B.X p=0) : e*B.Y p<0 := by
  have hn : B.Y p≠0 := by
    intro hz
    have heq : act B.N p=0 := Prod.ext hx hz
    exact SaddleForm.nonzero_act B.posN.ne' (h.nonzero hp.1.1) heq
  have hh := hp.2.2
  rw [hx] at hh
  exact lt_of_le_of_ne (by linarith) (mul_ne_zero he hn)

theorem same_ray (hp : p ∈ rim K) (hq : q ∈ rim K)
    (hx : B.X p=0) (hy : B.X q=0) (hpos : 0<B.Y p*B.Y q) : p=q := by
  have hn := right_ne_zero_of_mul hpos.ne'
  let a := B.Y p / B.Y q
  have ha : 0<a := div_pos_iff.mpr (mul_pos_iff.mp hpos)
  have hz : act B.N p = act B.N (a • q) := by
    rw [act_scale]
    exact Prod.ext (by change B.X p=a*B.X q; simp [hx,hy]) (div_mul_cancel₀ _ hn).symm
  have heq : p = a • q := by rw [←inv_act B.N p B.posN.ne',hz,inv_act _ _ B.posN.ne']
  rw [heq,rim_eq hq (heq ▸ hp) ha,one_smul]

theorem part_u (hp : p ∈ B.part K b e) (hx : 0<B.X p) : 0 ≤ e*(b-B.u p) := by
  have he : (e*(b-B.u p))*B.X p=e*(b*B.X p-B.Y p) := by unfold u;field_simp
  exact nonneg_of_mul_nonneg_left (he.symm ▸ hp.2.2) hx

theorem memPart (h : Guard f K) (ht : 0≤e*(b-t)) : B.boundary h t ∈ B.part K b e := by
  have hx := B.pos h t
  refine ⟨B.mem h t,by simpa [boundary,B.x_point] using hx.le,?_⟩
  rw [boundary,B.x_point,Y,B.point_frame]
  linarith only [mul_nonneg ht hx.le]

structure Ridge (B : Face) (h : Guard f K) (b : ℝ) : Prop where
  peak : ∀ t, B.radius h t ≤ B.radius h b
  asc : StrictMonoOn (B.radius h) (Iic b)
  desc : StrictAntiOn (B.radius h) (Ici b)

theorem Vertical.ridge (v : B.Vertical f A w d) (h : Guard f K) : ∃ b, Ridge B h b := by
  obtain ⟨b,hb⟩ := B.peak h
  exact ⟨b,hb,((v.elevation h).slopes hb).1,((v.elevation h).slopes hb).2⟩

variable {h : Guard f K}

theorem Ridge.unique (g : Ridge B h b) (he : e≠0) : InjOn B.X (B.part K b e) := by
  intro p hp q hq hh
  rcases eq_or_lt_of_le hp.2.1 with hx|hx
  · have hy := hh.symm.trans hx.symm
    have h₁ := seam h he hp hx.symm
    have h₂ := seam h he hq hy
    have hpos := mul_pos_of_neg_of_neg h₁ h₂
    rw [mul_mul_mul_comm,←pow_two] at hpos
    exact same_ray hp.1 hq.1 hx.symm hy (pos_of_mul_pos_right hpos (sq_nonneg e))
  have hy : 0<B.X q := hh ▸ hx
  have ha := part_u hp hx
  have hb := part_u hq hy
  have hv : B.radius h (B.u p)=B.radius h (B.u q) :=
    ((B.is_rim h hx).mp hp.1).symm.trans (hh.trans ((B.is_rim h hy).mp hq.1))
  have hs : B.u p=B.u q := by
    rcases lt_or_gt_of_ne he with he|he
    · exact g.desc.injOn (sub_nonpos.mp (nonpos_of_mul_nonneg_right ha he))
        (sub_nonpos.mp (nonpos_of_mul_nonneg_right hb he)) hv
    exact g.asc.injOn (sub_nonneg.mp (nonneg_of_mul_nonneg_right ha he))
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right hb he)) hv
  exact (B.coords hx.ne').trans ((congrArg₂ B.point hs hh).trans (B.coords hy.ne').symm)

theorem Ridge.exists_at (_g : Ridge B h b) (he : e≠0) (ht : t ∈ Icc 0 (B.radius h b)) :
    ∃ p ∈ B.part K b e, B.X p=t := by
  rcases eq_or_lt_of_le ht.1 with rfl|hp
  · let z := act B.M (0,-e)
    have hn := SaddleForm.nonzero_act B.posM.ne' (show ((0,-e):Plane) ≠ 0 by simp [he])
    obtain ⟨r,hr,hp⟩ := h.point hn
    have hf : act B.N (r • z)=(0,-r*e) := by rw [act_scale,N,inv_act _ _ B.posM.ne']; simp
    have hx : B.X (r • z)=0 := congrArg Prod.fst hf
    have hy : B.Y (r • z)= -r*e := congrArg Prod.snd hf
    refine ⟨r • z,⟨hp,hx.ge,?_⟩,hx⟩
    rw [hx,hy];linarith [mul_nonneg hr.le (sq_nonneg e)]
  obtain ⟨l,hl,r,hr,hlo,hhi⟩ := B.tiny h hp b
  have hc := B.continuous_radius h
  have hu : ∃ u, 0≤e*(b-u) ∧ B.radius h u=t := by
    rcases le_total 0 e with he|he
    · obtain ⟨s,hs,heq⟩ := intermediate_value_Icc hl.le hc.continuousOn ⟨hlo.le,ht.2⟩
      exact ⟨s,mul_nonneg he (sub_nonneg.mpr hs.2),heq⟩
    obtain ⟨s,hs,heq⟩ := intermediate_value_Icc' hr.le hc.continuousOn ⟨hhi.le,ht.2⟩
    exact ⟨s,mul_nonneg_of_nonpos_of_nonpos he (sub_nonpos.mpr hs.1),heq⟩
  obtain ⟨s,hs,heq⟩ := hu
  exact ⟨B.boundary h s,memPart h hs,(B.x_point _ _).trans heq⟩

end Chambers.Wheel.Face
