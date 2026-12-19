import SkiesHavenFalls261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Vale (forward wind start Seat depth)
variable {i:ℝ} (g:Squall v f p) (h:Ideal v f p)
def drift (p:Params) (i:ℝ) (z:Tube):=forward (-wind p i) z.1.2 z.2
theorem drift_reg (p:Params) (i:ℝ) (z:Tube):AnalyticAt ℝ (drift p i) z:=
  (Vale.forward_reg _ _).comp_of_eq ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd) rfl
theorem drift_start (p:Params) (i:ℝ) (z:ℝ×Patch):drift p i (z,0)=z.2:=start _ _
theorem drift_base (i:ℝ):drift p i (stop g)=code p:=start _ _
include h
theorem Squall.cores (hr:Down p g.r) (hg:0<grade p) (hi:0 ≤ i):
    ∀ᶠ z in 𝓝 (stop g),Present v f z.1→Vale.depth z.1.2=0→0<z.2→
      ∃y,Vale.Core (form (drift p i z)) (vertex (form (drift p i z))) y:=by
  obtain ⟨a,ha⟩:=Vale.pin h.toMark
  have hc:=(drift_reg p i (stop g)).continuousAt.tendsto
  rw [drift_base] at hc
  have ht:=Vale.bud_near h.toMark ha
  have hv:=hc.eventually ht
  rcases hr.2.lt_or_eq with hf|hf
  · obtain ⟨u,_,hu⟩:=Vale.first_range hr.1 hf (lt_add_one g.r)
    filter_upwards [hv,hc.eventually (hu.2.1.stays h.toMark ha)] with z hz hk _ hd _
    exact ⟨u,(hz ((Vale.depth_same ..).trans hd)).2 ▸ hk⟩
  have hw:=Vale.at_fold h.toMark hg hr.1 hf ha hi
  have he:ContinuousAt (fun z:Tube=>z.1.2) (stop g):=by fun_prop
  filter_upwards [hv,he.eventually ht,hw] with z hz ha hw hj hd hs
  have hu:=hz ((Vale.depth_same ..).trans hd)
  have hk:Vale.echo a z.1=0:=by rw [Vale.echo,(ha hd).2];exact sub_eq_zero.mpr hj.2.1.fix
  have hB:Vale.Breach (form (drift p i z)) (a (drift p i z)):=hw hk hs
  rw [hu.2] at hB
  exact breach_core hu.1.zero hu.1.pos hB

theorem Squall.no_cross (hn:¬Coast.Gust.Basis (-1) f) (hu:Cross p (vertex p) g.r):False:=by
  have hr:=g.falls h hu
  have hg:0<grade p:=(show Vale.Contact p from ⟨_,hr⟩).grows h.toMark
  obtain ⟨i,hi,hv⟩:=g.seat h hg
  let F:=drift p i
  have hF:=drift_reg p i (stop g)
  have he:=h.near (show (fun _:Tube=>v) (stop g)=v from rfl) (drift_base g i)
    ⟨continuousAt_const,continuousAt_const,continuousAt_const,hF.continuousAt⟩
  have hs:=hv.maintains h.toMark.toArea (Vale.tangent h.toMark i).neg
  have ht:ContinuousAt (fun z:Tube=>(z.1.2,z.2)) (stop g):=by fun_prop
  have hh:∀ᶠ z in 𝓝 (stop g),Present v f z.1→0<z.2→∃a,v.Linking (form (F z)) a:=by
    filter_upwards [he,ht.eventually hs,g.cores h hr hg hi] with z he hs hj hk hv
    have hd:Vale.depth z.1.2=0:=Vale.depth_zero (hk.1.sector hn).1
    have hz:=he hk.1.1.1 ((Vale.depth_same ..).trans hd) (hs hv (.inr hk.1.1.2.1.opens))
    obtain ⟨y,hy⟩:=hj hk hd hv
    exact hz.projection hy
  have ha:=g.sail (V:=fun _=>v) hF (drift_start p i) rfl
    (fun _=>⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_const⟩) hh
  obtain ⟨t,ht,hj⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and ha).exists
  have h₁:p.A≤p.A+t*p.direction.A:=by
    have hk:=h.floor hj
    change p.A≤p.A+t*(- -p.direction.A) at hk
    rwa [neg_neg] at hk
  exact (lt_of_sub_neg (by linarith only [mul_neg_of_pos_of_neg ht h.toMark.toArea.decrease])).not_ge h₁
end Chambers.Skies.Median.Haven