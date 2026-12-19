import AscendMixedTrap261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p)

theorem higher_index (ht : 0<p.θ) : u.high<u.low := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  have hh := u.north.shape hk u.good.endneg
  have he : rho u.high-rho u.low= -p.k*p.θ := by
    unfold high low rho Params.θ
    rw [←hh.2.1]
    field_simp
    ring
  have hd := u.compare ht.ne'
  rw [he] at hd
  exact sub_neg.mp (neg_of_mul_pos_right hd (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) ht).le)

structure Upweight (u : Flight p) (n : ℝ) : Prop where
  high : 2<n
  west : 0< -(1+p.q)+n*p.q
  north : 0<1+(2*p.q-n)*slope u.b

theorem weight_up (ht : 0<p.θ) : ∃ n, Upweight u n := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  obtain ⟨hr,_,h₂,_⟩ := u.north.shape hk u.good.endneg
  have hd := (lt_div_iff₀ (show 0<1+2*p.q by positivity)).mp (u.higher_index ht)
  unfold high Params.k at hd
  unfold Params.k at h₂
  have hh : 2<(1+p.q)/p.q := (lt_div_iff₀ hq).mpr (by linarith only [u.good.upper])
  have he : (1+p.q)/p.q < (1+2*p.q*slope u.b)/slope u.b :=
    (div_lt_div_iff₀ hq hr).mpr (by linarith only [hd])
  obtain ⟨n,hn,hn'⟩ := exists_between he
  refine ⟨n,hh.trans hn,?_,?_⟩
  · linarith only [(div_lt_iff₀ hq).mp hn]
  linarith only [(lt_div_iff₀ hr).mp hn']

theorem growth_rates {n : ℝ} (h : Upweight u n) : 0<u.limitRate n west ∧ 0<u.limitRate n u.b := by
  constructor
  · simpa [limitRate,radial,hom,model,west] using h.west
  have he : u.limitRate n u.b=(1+(2*p.q-n)*slope u.b)*u.b.1.2 := by
    unfold limitRate
    rw [u.northern]
    unfold slope Params.k
    have h₂ := u.north.upper.ne'
    field_simp;ring
  rw [he]
  exact mul_pos h.north u.north.upper

end Chambers.Bautin.Sky.Flight
