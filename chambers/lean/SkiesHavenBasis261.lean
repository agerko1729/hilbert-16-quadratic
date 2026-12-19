import SkiesHavenShot261
import SkiesHavenDrift261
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
def mist (v:Deck) (z:Tube):=slip z.1.2 (v.adjust z.2)
theorem mist_start (v:Deck) (z:ℝ×Patch):mist v (z,0)=z.2:=by simp [mist,v.adjust_zero,slip_zero]
theorem mist_reg (v:Deck) (z:Tube):AnalyticAt ℝ (mist v) z:=by
  have hh:AnalyticAt ℝ (fun u:Tube=>v.adjust u.2) z:=(v.adjust_reg z.2).comp analyticAt_snd
  have he:=hh.contDiffAt (n:=⊤)
  apply ContDiffAt.analyticAt
  unfold mist slip;fun_prop
theorem mist_match {z:Tube} (h:v.fit (form z.1.2)):(v.lower z.2).fit (form (mist v z)):=by
  refine ⟨h.1,?_⟩
  change (v.lower z.2).C/(v.lower z.2).B^2=(form z.1.2).C-v.adjust z.2
  rw [Deck.adjust,h.2];ring
variable (g:Squall v f p) (h:Ideal v f p) (hn:¬Coast.Gust.Basis (-1) f)
include h hn
theorem Squall.no_zero (hr:g.r=0):False:=by
  have hk:stop g=seed p:=by rw [stop,seed,hr]
  have hg:=g.fades h hn hr
  obtain ⟨a,ha⟩:=Vale.pin h.toMark
  obtain ⟨H⟩:=(Vale.point_trace h.toMark).sectionFlow
  have hq:0<p.q:=h.fit.1 ▸ v.tilt
  have hf:=mist_reg v (stop g)
  have hc:=v.lower_cont (p:=p) 0
  have hj:Deck.Flow (fun z:Tube=>v.lower z.2) (mist v) (stop g):=
    ⟨hc.k.comp_of_eq continuousAt_snd rfl,continuousAt_const,continuousAt_const,hf.continuousAt⟩
  have he:=h.near (V:=fun z:Tube=>v.lower z.2) (a:=stop g) v.back_lower (mist_start v _) hj
  let J:=fun z:Tube=>(z.1,v.adjust z.2)
  have ht:Tendsto J (𝓝 (stop g)) (𝓝 (seed p)):=by
    have hu:J (stop g)=seed p:=by simp [J,hk,seed,v.adjust_zero]
    rw [←hu];exact (continuousAt_fst.prodMk ((v.adjust_reg 0).continuousAt.comp_of_eq continuousAt_snd rfl)).tendsto
  have hi:=ht.eventually (shot_pass h.toMark ha H hg hq)
  have hw:∀ᶠ z in 𝓝 (stop g),Present v f z.1→0<z.2→∃a,(v.lower z.2).Linking (form (mist v z)) a:=by
    filter_upwards [he,hi] with z he hi ha ht
    have hj:=(ha.1.sector hn).1
    have hz:=v.adjust_pos _ ht
    have hv:=he (mist_match ha.1.1.1) ((slip_depth ..).trans (Vale.depth_zero hj)) (slip_side ha.1.1.2.1 hz)
    exact hv.projection (hi hj ha.2 hz)
  have hl:=g.sail hf (mist_start v) v.back_lower (fun t=>v.lower_cont (p:=p) t) hw
  let F:=fun t:ℝ=>mist v ((g.r,code p),t)
  have he:F 0=code p:=mist_start v _
  have hj:Tendsto F (𝓝 0) (𝓝 (code p)):=by
    rw [←he];exact (hf.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).tendsto
  obtain ⟨s,hs,h₁,h₂⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and (hl.and
    ((hj.eventually (Index.stays (v:=code p) h.toMark.toArea.toIndex)).filter_mono nhdsWithin_le_nhds))).exists
  have h₃:=h₁.nonneg hn h₂
  change 0≤grade (form (slip (code p) (v.adjust s))) at h₃
  rw [slip_grade,form_code,hg,zero_sub] at h₃
  exact (neg_neg_of_pos (mul_pos (gain_pos h.toMark hq) (v.adjust_pos s hs))).not_ge h₃
omit h hn
theorem Deck.Linking.basis (h:v.Linking p f):Coast.Gust.Basis (-1) f:=by
  by_contra hn
  obtain ⟨u,hu,⟨g⟩⟩:=ideal h hn
  exact g.land.elim (g.no_zero hu hn) (g.no_cross hu hn)
end Chambers.Skies.Median.Haven

namespace Chambers.Skies.Median.Coast.Gust
open Trine
variable {w:Data} {f:Coeff}
theorem extra_basis (h:Wave.Tide.Extra w) (hv:Holds (-1) w f):Basis (-1) f:=by
  obtain ⟨p,k,ho,ha⟩:=extra_bay h
  exact ((k.attained ho h.2.1 (ha.theta.trans ha.back) h.2.2.2.2.1).link.mpr hv).basis
theorem sink_basis (h:Backing 2 (-1) w):Basis (-1) w.f:=by
  rcases Wave.Tide.sink_ext h with h|⟨u,hv,he⟩
  · exact h
  exact extra_basis hv he
theorem sink_connected:Bridges (Backing 2 (-1)):=fun _ _ hw hz=>(sink_basis hw).join (sink_basis hz)
end Chambers.Skies.Median.Coast.Gust