import HoldKey261
import SectorOneRest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Twin
open Node.Elliptic (Usable Related)
variable {f:Coeff} {x:SecWeak.Row} {P:Base} {r:ℝ}
theorem lock.reached (h:lock f) (hx:sizes x 0=(1,1)) (hj:JoinedIn U (reflect x) f):
    ConnectedComponents.mk x∈Branch.covered:=by
  obtain ⟨P,⟨r,hr⟩,hs,hp,ht⟩:=h
  obtain ⟨k⟩:=key_of hr hs
  obtain ⟨a,t,hg,hb,hs,he,hu,hj',ho,hl,hi⟩:=k.opens (tract_apex hr) hp ht
  have hpath:=hj.trans hj'
  have hh:=mk_eq_of_joined hpath.joined_subtype
  have hT:(sphereOrbits (reflect x)).encard=(sphereOrbits (a.form t)).encard:=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp hh) mem_connectedComponent
  have hf:=hpath.target_mem
  rw [sphere_count_eq (nonneutral hpath.source_mem),sphere_count_eq (nonneutral hf)] at hT
  have hG:(field (a.form t)).cycles.encard=1:=hT.symm.trans
    (congrArg Prod.fst ((sizes_reflect x.val 0).symm.trans hx))
  have hN:((field (a.form t)).nest (1,0)).encard=1:=le_antisymm
    ((encard_mono (show (field (a.form t)).nest (1,0) ⊆ (field (a.form t)).cycles from
      fun _ h=>h.1)).trans_eq hG) (one_le_encard_iff_nonempty.mpr ho)
  have hv:¬occupied (a.form t) (-1,0):=by
    intro hu
    have h:=unique_of_equal (p:=(1,0)) (hG.trans hN.symm) hu
    norm_num at h
  have hc:=a.good_degree hg (regular_of_mem hf) hl
  have h₁:(1:ℝ)^2=1:=by norm_num
  have hμ:a.μ≠0:=by
    obtain ⟨G,hG,_,hS⟩:=ho
    exact Pair.nonzero_skew hg hc he ⟨hG.1,hS,a.root h₁⟩ (a.regular_axis hg h₁)
  have ha:a.Rider t 1:=⟨⟨hg,hμ,hc,(a.delta_eq t 0).trans_ne (delta_ne_zero hf)⟩,h₁,hf,
    a.source he h₁,ho,hN.le,hv⟩
  obtain ⟨b,hb⟩:=Branch.ready.of_branch hpath ha (ha.step hu) hi he (.inr ⟨hb,hs⟩)
  exact ⟨b,x,hb,rfl⟩
def doubles := ∀(f:Coeff)(P:Base)(r:ℝ),Stop f P r → P.first<0 → Rich.surplus P r=0 → lock f
theorem one_of_doubles (h:doubles):Affine.countOne 1=13:=by
  apply OneOrbit.Plus.enough
  rintro _ ⟨x,hx,hs,rfl⟩
  rcases Branch.exhaust hx hs with ⟨b,hb⟩|⟨a,e,ha,hj⟩
  · exact ⟨b,x,hb,rfl⟩
  obtain ⟨P,hP⟩:=start ha
  obtain ⟨Q,r,hr⟩:=land hP
  rcases hr.merit.eq_or_lt with ht|ht
  · exact (hr.level ht).reached hs hj
  exact (h _ _ _ hr ht (hr.either.resolve_left ht.ne)).reached hs hj
end Chambers.Sct.Hold