import ReefConnect261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
open FourCycles Confinement Ascend
variable {f:Coeff} {m:Plane} {ε r:ℝ}
theorem above {f:ℝ→ℝ} (hr:r∈Ioo 0 ε) (h:f r=0) (hd:deriv f r≠0):∃ y∈Ioo 0 ε,0<f y:=by
  rcases hd.lt_or_gt with hd|hd
  · have h:=eventually_nhdsWithin_sign_eq_of_deriv_neg hd h
    obtain ⟨y,hy,hp⟩:=((show ∀ᶠ y in 𝓝[<] r,y∈Ioo 0 r from Ioo_mem_nhdsLT hr.1).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y,⟨hy.1,hy.2.trans hr.2⟩,sign_eq_one_iff.mp (hp.trans (sign_pos (sub_pos.mpr hy.2)))⟩
  have h:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd h
  obtain ⟨y,hy,hp⟩:=((show ∀ᶠ y in 𝓝[>] r,y∈Ioo r ε from Ioo_mem_nhdsGT hr.2).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨y,⟨hr.1.trans hy.1,hy.2⟩,sign_eq_one_iff.mp (hp.trans (sign_pos (sub_pos.mpr hy.1)))⟩
theorem sign (hf:f∈U) (hm:Corners.Room f m) (hh:(field f).T (1,0)=0)
    (hs:Little f m ε) (i:Kind):∃r∈Ioo 0 ε,Rock.D (field f) m r*i.s<0:=by
  obtain ⟨G,hg,hg'⟩:=hs
  have hz:=(field_eval ..).trans hm.zero
  have hs:=hm.surround hg
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  let y:=u true
  have hy:y<ε:=by
    have hh:=hg' (he true)
    rwa [Metric.mem_ball,launch_dist,abs_of_pos hu] at hh
  have ht:y∈hits (field f) m:=⟨disk_return hg hs hz hh hu (he true) _ ⟨hu,le_rfl⟩,
    sub_eq_zero.mpr (periodic_fixed hg hs hz hh hu (he true))⟩
  have hd:=simple_hit (nonneutral hf) hz ht
  have he:deriv (fun r=> -Rock.D (field f) m r*i.s) y≠0:=by
    rw [((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.fun_neg.mul_const i.s).deriv]
    exact mul_ne_zero (neg_ne_zero.mpr hd) i.nz
  obtain ⟨r,hr,hh⟩:=above ⟨hu,hy⟩ (show -Rock.D (field f) m y*i.s=0 from by rw [Rock.D,ht.2,neg_zero,zero_mul]) he
  exact ⟨r,hr,by linarith only [hh]⟩
def target (w:Site) (r:ℝ):Arg:=(((w.1,w.2.1),r),w.2.2)
theorem strike (he:Ready w) (hc:0<rise w) (hf:G w∈U) (hz:w.1∈Domain i) (ht:0<w.2.2*i.s)
    (hs:Little (G w) mark ε):∃r∈Ioo 0 ε,Strikes i (target w r):=by
  have hh:(field (G w)).T (1,0)=0:=by simp [field,G,place,raw,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
  have hm:Corners.Room (G w) mark:=⟨Corners.ChamberTag he.hi hc rfl rfl rfl,starts _,by rw [area];exact he.large⟩
  obtain ⟨r,hr,hh⟩:=sign hf hm hh hs i
  exact ⟨r,hr,hz,hr.1,ht,hh⟩
end Lens
end Chambers.Rock.Reef