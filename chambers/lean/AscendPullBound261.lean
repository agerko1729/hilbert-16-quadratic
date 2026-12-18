import AscendFlatCubic261

/-! Properness of the normalized rate along the saddle
graph. Its denominator stays positive even at the two
ends. Its numerator grows only linearly on a monotone graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
open Ascend (Base)
variable {p : Params} (u : Flight p) {y : ℝ} {v : Base}

theorem swept_inside (hv : v∈u.swept) (ht : v.1∈Ioo 0 1) : ∃ y, 0<y ∧ u.sheet y=v := by
  obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp hv
  choose f hf he using hz
  have hs : Tendsto (fun n => wing (f n)) atTop (𝓝 v.1) :=
    h.fst_nhds.congr' (Eventually.of_forall fun n => congrArg Prod.fst (he n).symm)
  let y := v.1/(1-v.1)
  have hy : 0<y := div_pos ht.1 (sub_pos.mpr ht.2)
  have ha : Tendsto f atTop (𝓝 y) := by
    refine (hs.div (tendsto_const_nhds.sub hs) (sub_pos.mpr ht.2).ne').congr'
      (Eventually.of_forall fun n => ?_)
    have hh : 0<f n := hf n
    change wing (f n)/(1-wing (f n))=f n
    rw [wing_id hh]
    unfold wing
    field_simp
  have hh : ContinuousAt u.sheet y := by
    have hm := (u.tangent_rate hy).continuousAt
    have hv := u.ratioTerm_cont hy
    unfold sheet wing
    fun_prop (disch:=positivity)
  exact ⟨y,hy,tendsto_nhds_unique ((hh.tendsto.comp ha).congr' (Eventually.of_forall he)) h⟩

def rateQ (p : Params) (v : Base) := v.2.1*v.1^2+off p*v.1*(1-v.1)+(g p-dip p)*(1-v.1)^2
theorem rate_eq (hy : 0<y) : rateQ p (u.sheet y)=run p (u.tangent y) y/(1+y)^2 := by
  unfold rateQ sheet wing run
  field_simp;ring

theorem rate_pos (hv : v∈u.swept) : 0<rateQ p v := by
  obtain ⟨hl,hr⟩ := u.swept_mem hv
  rcases hl.eq_or_lt with he|he
  · simpa [rateQ,←he] using u.initial_speed
  rcases hr.eq_or_lt with hf|hf
  · have hh := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).1
    simpa [rateQ,hf,u.swept_high hv hf] using hh
  obtain ⟨y,hy,rfl⟩ := u.swept_inside hv ⟨he,hf⟩
  rw [u.rate_eq hy]
  exact div_pos (u.run_pos hy) (by positivity)

theorem res_bounded (hn : u.firstValue≤slope u.b) :
    ∃ D : ℝ, ∀ y, 0<y → res p (u.tangent y) y/(1+y)∈Icc 0 D := by
  let G (v : Base) := railB p v.2.1*v.1+res p v.2.1 0*(1-v.1)
  have hg : Continuous G := by unfold G railB res;fun_prop
  obtain ⟨D,hD⟩ := (u.swept_compact.image hg).bddAbove
  refine ⟨D,fun y hy => ?_⟩
  let m := u.tangent y
  have he := u.ratio_nonneg hn hy
  have hp := u.run_pos hy
  have hv : 0≤res p m y := by
    by_contra! hn
    exact he.not_gt (div_neg_of_neg_of_pos hn hp)
  have ha : railA p m≤0 := by
    rcases (u.tangent_under hn hy).eq_or_lt with he|he
    · change m= _ at he
      rw [u.rail_gap,he,sub_self,zero_mul]
    exact (u.angle_left he).le
  refine ⟨div_nonneg hv (by positivity),le_trans ?_ (hD (mem_image_of_mem _ (u.sheet_mem hy)))⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : G (u.sheet y)*(1+y) = railB p m*y+res p m 0 := by
    unfold G sheet wing m;field_simp;ring
  rw [hh]
  change res p m y≤_
  rw [res_expand p m y]
  linarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg y)]

end Chambers.Bautin.Sky.Flight