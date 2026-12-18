import AscendEachCool261

/-! Necessary initial signs for the two mixed arcs.
    Their force coefficients always have opposite signs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin.Sky (Flight res railB railA off g dip)
variable {p : Params} {b : FourCycles.Positive.Profile} {y : ℝ} {x : U}

def level (p : Params) := res p (angle p 0) 0/(unit p*p.A*J p)
def rail₀ (p : Params) := angle p (level p)
def flow (p : Params) := railB p (rail₀ p)

theorem Plank.eq (h : Plank p b) : level p = B p*b.ρ*b.S/(p.A*J p) := by
  have hv := (bounds h.band.toLargerSide).2.2.2.2.ne'
  rw [level,(horizontal h.band.toLargerSide h.toRepresents 0).1,mul_zero,sub_zero,mul_assoc (unit p) p.A]
  exact mul_div_mul_left _ _ hv

theorem Plank.level (h : Plank p b) : OneEach.level p∈Ioc (0:ℝ) 1 := by
  rw [h.eq]
  obtain ⟨hb,_,hj,_,_⟩ := bounds h.band.toLargerSide
  have hd := mul_pos h.band.pos (zero_lt_one.trans hj)
  exact ⟨div_pos (mul_pos (mul_pos (by linarith only [hb]) b.ρ_pos) b.S_pos) hd,
    (div_le_one hd).mpr (h.band.cap h.toRepresents)⟩

theorem Plank.at_zero (h : Plank p b) : res p (rail₀ p) 0=0 := by
  have he := mul_pos h.band.pos (zero_lt_one.trans (bounds h.band.toLargerSide).2.2.1)
  rw [rail₀,(horizontal h.band.toLargerSide h.toRepresents _).1,h.eq,mul_div_cancel₀ _ he.ne',sub_self,mul_zero]

theorem Strong.strict (h : Strong p) : level p<1 := by
  obtain ⟨m,hm,hg⟩ := h.descends
  obtain ⟨n,hn,hh⟩ := h.flip.descends
  obtain ⟨b,hb⟩ := h.plank
  rw [hb.eq,div_lt_one (mul_pos h.pos (zero_lt_one.trans (bounds h.toLargerSide).2.2.1))]
  exact ceiling h.toLargerSide hb.toRepresents
    (dual_limit hm (.inl hg) hh (fun _ hp=>(hn.sign_R (hn.upper.trans hp)).2.mpr hp))

theorem flip_level (h : LargerSide p) : level p.flipped=level p := by
  unfold level
  rw [show angle p.flipped 0=angle p 0 from rfl,(Bautin.Sky.dual_rail h _).1]
  change _/(unit p*(1/p.A)*J p)=_
  have := (bounds h).2.2.2.2
  have := (bounds h).2.2.1
  have := h.pos
  field_simp

theorem flip_flow (h : LargerSide p) : flow p.flipped= -flow p/p.A := by
  unfold flow rail₀
  rw [flip_level h]
  exact (Bautin.Sky.dual_rail h _).2

theorem Plank.first (h : Plank p b) (u : Flight p) : u.firstValue=rail₀ p := by
  have ht := h.at_zero
  rw [Bautin.Sky.first_sign u] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (Bautin.Sky.first_weight u).ne')

theorem Plank.compare (h : Plank p b) (u : Flight p) : ∃y>0,0≤res p (rail₀ p) y := by
  have ht := (h.band.start u).2
  let a := u.firstValue
  let f := fun z : Plane=>(1-p.k*(z.1+a))*z.2^2+(1-p.A+(2*p.q-1)*off p)*z.2-(g p+2*p.q*dip p)
  have hf : Continuous f := by unfold f;fun_prop
  have he : f (a,0)<0 := by unfold f;linarith only [Bautin.Sky.first_weight u]
  have hv := (u.tangent_low.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually
    (hf.continuousAt.eventually_mem (Iio_mem_nhds he))
  obtain ⟨y,hy,hv⟩ := (eventually_mem_nhdsWithin.and hv).exists
  have hb := (le_div_iff₀ (u.run_pos hy)).mp (u.ratio_nonneg ht hy)
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (u.tangent_over ht hy)) hv.le
  refine ⟨y,hy,?_⟩
  rw [←h.first u]
  change (u.tangent y-a)*f (u.tangent y,y)≤0 at hs
  unfold res f a at *
  linarith only [hs,hb]

theorem Plank.mixed (h : Plank p b) (u : Flight p) : 0≤flow p ∧ (OneEach.level p<1 → 0<flow p) := by
  obtain ⟨y,hy,ht⟩ := h.compare u
  rw [Bautin.Sky.res_expand,h.at_zero,add_zero] at ht
  change 0≤railA p (rail₀ p)*y^2+flow p*y at ht
  have hk : railA p (rail₀ p)≤0 := (angled h.band.toLargerSide h.level).2.2
  refine ⟨nonneg_of_mul_nonneg_left (by linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg y)]) hy,?_⟩
  intro hh
  have hA : railA p (rail₀ p)<0 := by
    rw [rail₀,angular h.band.toLargerSide]
    apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (bounds h.band.toLargerSide).2.2.2.2 (sub_neg.mpr hh))
    have hv := width h.band.toLargerSide
    linarith only [mul_lt_mul_of_pos_left hh hv.1,hv.2,(bounds h.band.toLargerSide).1]
  exact pos_of_mul_pos_left (by linarith only [ht,mul_neg_of_neg_of_pos hA (sq_pos_of_pos hy)]) hy.le

end Chambers.Ascend.Duets.OneEach