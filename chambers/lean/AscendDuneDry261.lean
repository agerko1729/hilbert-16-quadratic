import AscendDuneLat261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

variable {u : Site} {z : Space}
variable {N : Network u.emit} {a b : Space} {v : ℝ→Space}
open Function

theorem fixed_axis (h : z∈disk) (hw : z.2=0) (hx : X z=0) : Y z≠0 ∧ compact u.emit z=0 := by
  have hz : z.1.1=0 := hx
  have ht : z.1.2^2=1 := by simpa [hw,hz] using h.1
  have hh := (north (u:=u) h hw hx).1
  refine ⟨fun he=>?_,?_⟩
  · simp [show z.1.2=0 from he] at ht
  rw [compact,hh]
  simp [hom,Site.emit,Y,hz,hw,pow_two]

theorem Canvas.dry (h : Canvas u) (hp : Pure u.emit) (hb : u.b≤0) (e : N.Track a b v)
    (ha : X a=0 ∨ X b=0) : ∀t,(v t).2=0 := by
  rcases N.height.dichotomy e with he|he
  · exact he
  have hv := h.lat hp hb e (fun t=>(e.orbit.mem t).2.lt_of_ne' (he t))
  have hc : Continuous Y := continuous_fst.snd
  have hy : Y ∘ v=fun _=>0 := funext hv
  rcases ha with ha|ha
  · have hz := hc.continuousAt.tendsto.comp e.start
    rw [hy] at hz
    have hh := N.isSaddle e.left
    exact ((fixed_axis (u:=u) hh.1 (hp.boundary hh) ha).1 (tendsto_nhds_unique hz tendsto_const_nhds)).elim
  have hz := hc.continuousAt.tendsto.comp e.stop
  rw [hy] at hz
  have hh := N.isSaddle e.right
  exact ((fixed_axis (u:=u) hh.1 (hp.boundary hh) ha).1 (tendsto_nhds_unique hz tendsto_const_nhds)).elim

theorem dry_rate (e : N.Track a b v) (hw : ∀t,(v t).2=0) :
    (∀t,HasDerivAt (X ∘ v) (back u (v t)*X (v t)) t) ∧ (∀t,X (v t)≠0) := by
  refine ⟨fun t=>?_,fun t he=>?_⟩
  · simpa [hw t] using x_rate e.orbit t
  exact e.orbit.moving t (fixed_axis (e.orbit.mem t) (hw t) he).2

theorem Canvas.knot (h : Canvas u) (hp : Pure u.emit) (hb : u.b≤0) (hz : z∈N.knots) :
    X z≠0 := by
  intro hn
  have hx : Continuous X := continuous_fst.fst
  have ha := N.isSaddle hz
  have h₁ := (north (u:=u) ha.1 (hp.boundary ha) hn).2
  have h₂ := (fixed_axis (u:=u) ha.1 (hp.boundary ha) hn).1
  have hs : back u z≠0 := h₁.trans_ne (mul_ne_zero (sub_pos.mpr h.hor).ne' h₂)
  rcases hs.lt_or_gt with hs|hs
  · obtain ⟨_,_,e⟩ := N.leaves hz
    obtain ⟨hd,hv⟩ := dry_rate e (h.dry hp hb e (.inl hn))
    exact hs.not_ge (Barrier.goes_left hd (hn ▸ hx.continuousAt.tendsto.comp e.start)
      ((back_cont u).continuousAt.tendsto.comp e.start) hv)
  obtain ⟨_,_,e⟩ := N.enters hz
  obtain ⟨hd,hv⟩ := dry_rate e (h.dry hp hb e (.inr hn))
  exact hs.not_ge (Barrier.goes_right hd (hn ▸ hx.continuousAt.tendsto.comp e.stop)
    ((back_cont u).continuousAt.tendsto.comp e.stop) hv)

theorem Canvas.clear (h : Canvas u) (hp : Pure u.emit) (ha : 0<u.a) (hb : u.b≤0) :
    ¬circuit u.emit := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hv : N.Sided X := by
    apply N.sided_of_up (L:=X) (fun _ _=>continuous_fst.fst.continuousAt) (fun _ h' => h.knot hp hb h')
      (fun _ _ _ e t=>(x_rate e.orbit t).differentiableAt)
    intro a b v e t ht
    rw [(x_rate e.orbit t).deriv,ht,mul_zero,zero_add]
    exact mul_pos ha (sq_pos_of_ne_zero fun hw=>e.orbit.moving t (fixed_axis (e.orbit.mem t) hw ht).2)
  have hw (p : Space) (hz : p∈N.knots) : Chambers.radial u.emit p=X p := by
    have he := N.isSaddle hz
    exact (rightward he.1 (hp.boundary he) ((axes_saddle h he (hp.boundary he)).resolve_left (h.knot hp hb hz))).1
  obtain ⟨a,b,v,e,he⟩ := N.inner_link
  obtain ⟨hl,hr⟩ := Network.pole_radial e (hp.boundary (N.isSaddle e.left)) (hp.boundary (N.isSaddle e.right)) he
  rcases hv with hv|hv
  · exact hl.not_gt ((hv _ (N.knot_mem e.left)).trans_eq (hw a e.left).symm)
  exact hr.not_gt ((hw b e.right).trans_lt (hv _ (N.knot_mem e.right)))

end Chambers.Ascend.Dune
