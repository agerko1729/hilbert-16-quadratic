import AscendEachCurve261
import AscendEachResponse261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

variable {K : Set Base} {d : Base} {l u : ℝ}
theorem Minimal.hot_exit (h : Minimal x p) (k : Mark p a) (hr : unitAt p (a (base p)) r)
    (ht : 0<p.R p.A) (hK : base p∈closure K) (hS : K⊆slice x p)
    (hd : Down p d) (hg : Guard p a r K d) : False := by
  have hh := heated k.toWell ((height_eq k.region.hp).symm.trans_gt ht)
  apply h.launch hK hS hd
  apply Eventually.self_of_nhds
  apply k.tilt
  rintro s (hs|hs)
  · exact (hh.ne' hs.2).elim
  rwa [unique_hot h.alert k ht hs hr]

theorem Minimal.endpoints (h : Minimal x p) (k : Mark p a) (hr : unitAt p (a (base p)) r)
    (ht : 0<p.R p.A) (hi : r∈Ioo l u) (hv : Duets.Span p (a (base p)) l u) :
    0≤D p (a (base p)) l ∧ D p (a (base p)) u≤0 := by
  obtain ⟨h₁,h₂⟩ := k.barrier hi hv
  constructor
  · by_contra! hn
    obtain ⟨d,hd,hh⟩ := choose h.alert ht k hr (.inl rfl)
    exact h.hot_exit k hr ht h.alert.close (fun _ h=>h) hd
      (ordinary k hr ((h₁ hn).mono (fun _ hi hu=>by simpa using hi hu)) hh)
  by_contra! hn
  obtain ⟨d,hd,hh⟩ := choose h.alert ht k hr (.inr rfl)
  exact h.hot_exit k hr ht h.alert.close (fun _ h=>h) hd
    (ordinary k hr ((h₂ hn).mono (fun _ hi hu=>by simpa using hi hu)) hh)

theorem Minimal.sign_change (h : Minimal x p) (k : Mark p a) (hr : unitAt p (a (base p)) r)
    (ht : 0<p.R p.A) :
    ∀ᶠy in 𝓝 r,HasRay p.field (a (base p)) y ∧
      (y<r → 0<D p (a (base p)) y) ∧ (r<y → D p (a (base p)) y<0) := by
  let he := heated k.toWell ((height_eq k.region.hp).symm.trans_gt ht)
  let hg := hr.1
  have h₁ := isolated (enclosed_good hg.surrounds hg.zero) he.ne' hg.ray.pos
    (disk_return hg.periodic hg.surrounds hg.zero (horiz p) hg.ray.pos hg.launch_mem)
  have hu : ∀ᶠz in 𝓝 (r,base p),HasRay (fit p z.2).field (a z.2) z.1 :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt k.smooth hg.ray hg.zero).2
  have hu' : ∀ᶠy in 𝓝 r,HasRay p.field (a (base p)) y :=
    (show ContinuousAt (fun y=>(y,base p)) r by fun_prop).eventually hu
  obtain ⟨l,u,hh,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu'
  obtain ⟨L,hL,hL'⟩ := exists_between hh.1
  obtain ⟨R,hR,hR'⟩ := exists_between hh.2
  filter_upwards [Ioo_mem_nhds hh.1 hh.2,eventually_nhdsWithin_iff.mp h₁] with y hy he
  refine ⟨hv hy,?_,?_⟩
  · intro hs
    exact (h.endpoints k hr ht ⟨hs,hR⟩ (fun z hz=>hv ⟨hy.1.trans_le hz.1,hz.2.trans_lt hR'⟩)).1.lt_of_ne (he hs.ne).symm
  intro hs
  exact (h.endpoints k hr ht ⟨hL',hs⟩ (fun z hz=>hv ⟨hL.trans_le hz.1,hz.2.trans_lt hy.2⟩)).2.lt_of_ne (he hs.ne')

theorem Minimal.third (h : Minimal x p) (k : Mark p a) (hr : unitAt p (a (base p)) r)
    (ht : 0<p.R p.A) : iteratedDeriv 3 (D p (a (base p))) r<0 := by
  let f := D p (a (base p))
  let hg := hr.1
  have hc : ContinuousAt f r := ((hg.ray.regular hg.zero).1.sub analyticAt_id).continuousAt
  have hh := h.sign_change k hr ht
  have hz : f r=0 := sub_eq_zero.mpr hg.fix
  have hd : deriv f r=0 := hr.2
  have hu : iteratedDeriv 2 f r=0 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    rcases lt_trichotomy (deriv (deriv f) r) 0 with hs|hs|hs
    · obtain ⟨t,ht,hu,he⟩ := ((show ∀ᶠt in 𝓝[<] r,t<r from eventually_mem_nhdsWithin).and
        ((hh.and (isLocalMax_of_deriv_deriv_neg hs hd hc)).filter_mono nhdsWithin_le_nhds)).exists
      exact ((he.trans_eq hz).not_gt (hu.2.1 ht)).elim
    · exact hs
    obtain ⟨t,ht,hu,he⟩ := ((show ∀ᶠt in 𝓝[>] r,r<t from eventually_mem_nhdsWithin).and
        ((hh.and (isLocalMin_of_deriv_deriv_pos hs hd hc)).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hz.symm.trans_le he).not_gt (hu.2.2 ht)).elim
  exact larger_cubic k.region (heated k.toWell ((height_eq k.region.hp).symm.trans_gt ht))
    (enclosed_good hg.surrounds hg.zero) k.upper hg.ray ⟨⟨⟨⟨hg.ray.pos,lt_add_one r⟩,hz⟩,hd⟩,hu⟩

end Chambers.Ascend.Duets.OneEach
