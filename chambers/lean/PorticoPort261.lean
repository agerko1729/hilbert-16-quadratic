import PorticoTided261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z:Data}
lemma Shelter.region (h:Shelter f (model u)) (hl:Open u) (hc:¬circuit (model u)):
    ∀ᶠz in 𝓝 u,Shelter f (model z) ∧ Open z ∧ ¬circuit (model z):=by
  exact ((continuous.tendsto _).eventually h.near).and (hl.near.and
    ((continuous.tendsto _).eventually (Limit.simple_no_circuit (home hl).simple (home hl).inf hc)))
lemma west (h:Shelter f (model u)) (hl:Open u) (hc:¬circuit (model u)) (ho:Solo f):
    Draft (model u) (delta top):=by
  have he:slide u top 0=u:=by simp [slide]
  have hi:Tendsto (slide u top) (𝓝[<] 0) (𝓝 u):=by
    have hh:Continuous (slide u top):=cont_slide
    simpa only [he] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  refine draft (G:=fun t=>model (slide u top t)) (t:=0) (by rw [he]) move_slide ?_
  exact (hi.eventually (Shelter.region h hl hc)).frequently.mono fun _ hh=>
    (hh.1.bordering (yard hh.2.1) trace hh.2.2).alone (yard hh.2.1) ho
lemma daylight (h:Shelter f (model u)) (hl:Open u) (hc:¬circuit (model u)) (ho:Solo f) (hs:0<score u):Known f:=by
  have hr:=home hl
  apply (h.bordering (yard hl) trace hc).finish ⟨hl,hs,?_,hc⟩
  rintro ⟨G,hG⟩
  have hg:=periodic_guard rot hr.det hG (hr.surround hG)
  exact (west h hl hc ho).dim hg hr
    (vertical hg (fun p hp he=>(RegularRim.of_orbit hG _ hp he).elim)) (lit hg trace hr.det (first.symm ▸ hs))
theorem aurora (h:Shelter f (model u)) (hl:Open u) (hc:¬circuit (model u)) (ho:Solo f) (hs:0≤score u):Known f:=by
  have he:slide u (one 0) 0=u:=by simp [slide]
  have hi:Tendsto (slide u (one 0)) (𝓝[>] 0) (𝓝 u):=by
    have hh:Continuous (slide u (one 0)):=cont_slide
    simpa only [he] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,hh,ht⟩:=((hi.eventually (Shelter.region h hl hc)).and eventually_mem_nhdsWithin).exists
  apply daylight hh.1 hh.2.1 hh.2.2 ho
  rw [one_score];exact add_pos_of_nonneg_of_pos hs (mul_pos ht (span_pos 0))
lemma to_ally (h:Border f (model u)) (hl:Open u) (hc:¬circuit (model u)) (ho:Solo f):Ally f:=by
  by_contra hn
  rcases le_or_gt 0 (score u) with hs|hs
  · exact hn (.inl (aurora (h.sky ho (yard hl) trace hc hn) hl hc ho hs))
  obtain ⟨z,hl,ha,hs,ht,hb,hc⟩:=(show Ember f u from ⟨hl,hs,h,hc⟩).move ho
  exact hn (.inl (aurora (hb.sky ho (yard hl) trace hc hn) hl hc ho hs.ge))
end Data
theorem solo_sector {a:Last.Row} (ha:a∈Last.sector 1 1 3):Solo a.val:=
  congrArg Prod.fst ((sizes_neg a.val 0).symm.trans ha.2.2)
theorem port {a:Last.Row} (ha:a∈Last.sector 1 1 3):Ally a.val:=by
  rcases landing ha with h|h|⟨u,hl,hb,hc⟩
  · exact .inl h
  · exact .inr h
  exact Data.to_ally hb hl hc (solo_sector ha)
end Chambers.Portico
