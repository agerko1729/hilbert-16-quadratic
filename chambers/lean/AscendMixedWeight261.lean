import AscendMixedSlope261

/-! For negative theta a single weight exponent makes the
separatrix cofactor strictly negative at both infinite saddles. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p)

theorem northern : radial (model p) u.b=u.b.1.1 := by
  have hb : (u.b.1,0)=u.b := Prod.ext rfl u.north.pole.symm
  have hn : saddle (model p) (u.b.1,0) := by rw [hb];exact u.north.rest
  obtain ⟨hv,_,ha,ht⟩ := Equator.data hn
  change u.b.1.1^2+u.b.1.2^2=1 at hv
  have hw := u.north.pole
  have hy := u.north.upper
  have he : p.k*u.b.1.1^2-u.b.1.1*u.b.1.2=p.C*u.b.1.2^2 := by
    apply mul_left_cancel₀ hy.ne'
    simp [ang,hom,model] at ha
    unfold Params.k;linarith only [ha]
  simp [radial,hom,model,hw]
  unfold Params.k at he
  linear_combination u.b.1.1*hv-u.b.1.1*he

theorem lower_index (ht : p.θ<0) : u.low<u.high := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  have hh := u.north.shape hk u.good.endneg
  have he : rho u.high-rho u.low= -p.k*p.θ := by
    unfold high low rho Params.θ
    rw [←hh.2.1]
    field_simp
    ring
  have hd := u.compare ht.ne
  rw [he] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd (mul_pos_of_neg_of_neg (neg_neg_of_pos hk) ht).le)

structure Weight (u : Flight p) (n : ℝ) : Prop where
  high : 2<n
  west : -(1+p.q)+n*p.q<0
  north : 1+(2*p.q-n)*slope u.b<0

theorem weight (ht : p.θ<0) : ∃ n, Weight u n := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  obtain ⟨hr,_,h₂,_⟩ := u.north.shape hk u.good.endneg
  have hd := (div_lt_iff₀ (show 0<1+2*p.q by positivity)).mp (u.lower_index ht)
  unfold high Params.k at hd
  unfold Params.k at h₂
  have hh : 2<(1+2*p.q*slope u.b)/slope u.b := (lt_div_iff₀ hr).mpr (by linarith only [h₂])
  have he : (1+2*p.q*slope u.b)/slope u.b < (1+p.q)/p.q :=
    (div_lt_div_iff₀ hr hq).mpr (by linarith only [hd])
  obtain ⟨n,hn,hn'⟩ := exists_between he
  refine ⟨n,hh.trans hn,?_,?_⟩
  · linarith only [(lt_div_iff₀ hq).mp hn']
  linarith only [(div_lt_iff₀ hr).mp hn]

theorem bounded_positive {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ y, 0<y → ContinuousAt f y)
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    ∃ C, 0<C ∧ ∀ y, 0<y → |f y|≤C := by
  obtain ⟨d,hd,h₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.abs.eventually (gt_mem_nhds (lt_add_one |a|)))
  obtain ⟨e,he⟩ := eventually_atTop.mp (hb.abs.eventually (gt_mem_nhds (lt_add_one |b|)))
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (show ContinuousOn (fun y => |f y|) (Icc d e) from
    fun y hy => (hf y (hd.trans_le hy.1)).abs.continuousWithinAt)
  refine ⟨max (|a|+1) (max (|b|+1) C),by positivity,?_⟩
  intro y hy
  rcases lt_or_ge y d with hw|hw
  · exact (h₀ ⟨hy,hw⟩).le.trans (le_max_left _ _)
  rcases le_or_gt e y with ht|ht
  · exact (he y ht).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hC ⟨y,⟨hw,ht.le⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem tangent_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |u.tangent y|≤C :=
  bounded_positive (fun _ hy => (u.tangent_rate hy).continuousAt) u.tangent_low u.end_high

end Chambers.Bautin.Sky.Flight
