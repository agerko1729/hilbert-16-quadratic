import AscendDuneHalf261
import AscendDuneMismatch261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Equal
open FourCycles (Params)
open Bautin.Sky (Mismatch Flight)
open Bautin (model)
local notation "WW" => FourCycles.Saddle.W
local notation "FF" => FourCycles.Saddle.F
local notation "JJ" => FourCycles.Saddle.J
local notation "SS" => FourCycles.Saddle.S
local notation "PP" => FourCycles.Saddle.pole
variable {c : Params} {l r : ℝ}

open FourCycles FourCycles.Saddle FourCycles.Confinement FourCycles.One.Stable
open Bautin.Sky

theorem avoiding (hu : Upper c) (hh : c.saddleRange) (hf : Pure (model c))
    (hm : Mismatch c) (hk : Mismatch c.flipped) : ¬circuit (model c) := by
  intro h
  obtain ⟨N⟩ := network_of_circuit h
  have hg := hu.mirror hh hf
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  obtain ⟨M,hM⟩ := Bautin.Sky.mirrored hh hv he
  have hn : Bautin.Sky.west∉M.knots := by
    intro hx
    obtain ⟨w⟩ := hg.flight hx
    exact Wing.impossible w (c.flipped_range hh) hk
  have hl : Bautin.Sky.west∉N.knots := by
    intro hx
    obtain ⟨w⟩ := hu.flight hx
    exact Wing.impossible w hh hm
  rcases lt_trichotomy v.1.2 0 with hs|hs|hs
  · exact hn (hg.west_of_north hM ⟨by simp [he],neg_pos.mpr hs,M.isSaddle hM⟩)
  · rcases yaxis v (N.isSaddle hv).1 he hs with rfl|rfl
    · exact hl hv
    exact hn (by simpa [Bautin.Sky.east,Bautin.Sky.west] using hM)
  exact hl (hu.west_of_north hv ⟨he,hs,N.isSaddle hv⟩)

theorem top_miss (h : c.saddleRange) (hm : Mismatch c)
    {G : Orbit} (hg : c.field.PeriodicOrbit G) (hs : G⊆upperHalfPlane) : False := by
  obtain ⟨v,hv,hu,⟨T,hT,hp⟩,rfl⟩ := hg
  let L : Loop c.field := ⟨v,hv,hu,T,hT,hp⟩
  obtain ⟨d⟩ := upper_twoArcs L h.1 h.2.2.2 (fun t=>hs (mem_range_self t))
  obtain ⟨l,n,hl,hlA,hAn,he,hw⟩ := (d.paired h).matched.1
  exact hm _ _ hl hlA hAn he hw

theorem cold (h : Sun c) (hb : 0<c.β) (hf : Pure (model c)) (he : c.field.eval m=0) (hy : m.2<0) :
    c.field.trace m<0 := by
  obtain ⟨_,_,hr,_,ht⟩ := station h he
  have hs := (div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp hb
  have hu : m.2< -1 := by
    rcases lt_trichotomy m.2 (-1) with hh|hh|hh
    · exact hh
    · exact (hs.ne' (hh ▸ hr)).elim
    exact ((rise hf hy hh hs.le).ne' hr).elim
  rw [ht,Params.h]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.pos)) (by linarith only [hu])) hy

theorem no_period (h : Sun c) (hb : 0<c.β) (hf : Pure (model c))
    (hm : Mismatch c) (hk : Mismatch c.flipped) {G : Orbit} (hg : c.field.PeriodicOrbit G) : False := by
  obtain ⟨z,hz,hs⟩ := Basin.encloses hg
  rcases (station h hz).1.lt_or_gt with hy|hy
  swap;exact top_miss h.range hm hg (upper_orbit hg hs hz hy)
  have ht := cold h hb hf hz hy
  have ho : z∈c.field.marks := ⟨G,strong_orbit hg hz (horiz c) ht.ne hs⟩
  have he := (c.flipConjugacy h.pos.ne').mark ho
  have hv : 0<(c.flipPoint z).2 := div_pos (neg_pos.mpr hy) h.pos
  obtain ⟨l,r,hl,hu,hv,ht,hw⟩ := ((regular_nest (c.flipped_range h.range) hv).matched he).1
  exact hk _ _ hl hu hv ht hw

theorem clear (h : Sun c) (hb : 0<c.β) (hf : Pure (model c))
    (hm : Mismatch c) (hk : Mismatch c.flipped) (he : c.field.eval m=0)
    (hy : 0<m.2) (ht : c.field.trace m=0) : Hopf.Clean (model c) m := by
  have hz := (evalu _ _).symm.trans he
  refine ⟨hz,hf _ hz,(trace _ _).symm.trans ht,fun _ he => (hf _ he).ne',h.infinity,
    avoiding (h.upper hf) h.range hf hm hk,?_,?_⟩
  · intro z T hT
    have hg := hT.projects
    rw [model_field] at hg
    exact no_period h hb hf hm hk hg
  intro z hz _ ht
  rw [←evalu] at hz
  rw [←trace] at ht
  rcases (station h hz).1.lt_or_gt with hr|hr
  · exact ((cold h hb hf hz hr).ne ht).elim
  exact h.upper_eq hf hy he hr hz

end Equal
end Chambers.Ascend.Dune
