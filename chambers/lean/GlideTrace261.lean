import GlideVertex261

/-! A directed cycle of tracks cannot cross the residual line.
An excursion to the wrong side propagates around the graph
in one of the two time directions. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {N : Network f} {A : Space → Space} {q : Space} (r : Rail g)

structure Trace (N : Network f) (g : Coeff) (A : Space → Space) : Prop where
  cont : Continuous A
  finite : ∀ q ∈ N.support, 0 ≤ (A q).2
  vertex : ∀ q ∈ N.knots, Vertex g (A q)
  turns : ∀ a b z, N.Track a b z → Glide g 1 (A ∘ z)

theorem impossible (h : Trace N g A) (hh : ∀ q ∈ N.support, r.H (A q) < 0) : False := by
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := spherical_tracks (N.go a ha a ha)
  apply lt_irrefl _ (hS.climb (r.J ∘ A) ?_ ?_)
  · intro q hq
    exact (r.contJ (h.finite _ (hS.sub hq)) (hh _ (hS.sub hq))).comp h.cont.continuousAt
  intro a b z hz _
  exact r.increasingJ (h.turns _ _ _ hz) (fun t => h.finite _ (N.track_mem hz _))
    (fun t => hh _ (N.track_mem hz _))

variable (h : Trace N g A) (hg : LeadingRegular g) (hr : Rotor g)
include h hg hr

theorem no_plus (hq : q ∈ N.support) : A q ∉ r.Bad 1 := by
  intro he
  have h₀ : ∃ a ∈ N.knots, A a ∈ r.Bad 1 := by
    rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
    · exact ⟨q,hq,he⟩
    exact ⟨b,hz.right,r.endpoint hg hr (h.turns _ _ _ hz) (h.vertex _ hz.right)
      ((h.cont.tendsto b).comp hz.stop) (t:=t) he⟩
  obtain ⟨a,ha,he⟩ := h₀
  have hh : ∀ b ∈ N.knots, A b ∈ r.Bad 1 := by
    intro b hb
    apply N.propagate (P:=fun q => A q ∈ r.Bad 1) _ ha he hb
    intro i j z hz hi
    have ht := h.turns _ _ _ hz
    exact r.endpoint hg hr ht (h.vertex _ hz.right) ((h.cont.tendsto j).comp hz.stop)
      (r.begins ht ((h.cont.tendsto i).comp hz.start) hi 0)
  apply r.impossible h
  rintro q (hq|⟨i,j,z,hz,t,rfl⟩)
  · exact (hh q hq).2
  exact (r.begins (h.turns _ _ _ hz) ((h.cont.tendsto i).comp hz.start) (hh _ hz.left) t).2

theorem no_minus (hq : q ∈ N.support) : A q ∉ r.Bad (-1) := by
  intro he
  have h₀ : ∃ a ∈ N.knots, A a ∈ r.Bad (-1) := by
    rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
    · exact ⟨q,hq,he⟩
    exact ⟨a,hz.left,r.endpoint hg hr (h.turns _ _ _ hz).reverse (h.vertex _ hz.left)
      (((h.cont.tendsto a).comp hz.start).comp tendsto_neg_atTop_atBot) (t:=-t) (by simpa using he)⟩
  obtain ⟨a,ha,he⟩ := h₀
  have hh : ∀ b ∈ N.knots, A b ∈ r.Bad (-1) := by
    intro b hb
    by_contra hn
    apply N.propagate (P:=fun q => A q ∉ r.Bad (-1)) _ hb hn ha he
    intro i j z hz hi hj
    have ht := (h.turns _ _ _ hz).reverse
    exact hi (r.endpoint hg hr ht (h.vertex _ hz.left)
      (((h.cont.tendsto i).comp hz.start).comp tendsto_neg_atTop_atBot)
      (r.begins ht (((h.cont.tendsto j).comp hz.stop).comp tendsto_neg_atBot_atTop) hj 0))
  apply r.impossible h
  rintro q (hq|⟨i,j,z,hz,t,rfl⟩)
  · exact (hh q hq).2
  simpa using (r.begins (h.turns _ _ _ hz).reverse
    (((h.cont.tendsto j).comp hz.stop).comp tendsto_neg_atBot_atTop) (hh _ hz.right) (-t)).2

theorem correct_side (hq : q ∈ N.support) : 0 ≤ r.H (A q) := by
  by_contra! he
  have ha : (A q).1.1 ≠ 0 := by
    rcases hq with hq|⟨i,j,z,hz,t,rfl⟩
    · rcases h.vertex _ hq with ⟨hw,hv,hd⟩|⟨hw,hn,hu⟩
      · rw [r.affH hw.ne',show r.L (affine (A q))=0 from r.knots _ hv hd,mul_zero] at he
        exact he.false.elim
      exact (r.pole hg hw hn hu).1
    exact left_ne_zero_of_mul (r.hsign ((h.turns _ _ _ hz).turns t) he.le).ne'
  rcases lt_or_gt_of_ne (mul_ne_zero r.skew ha) with hm|hm
  · exact r.no_minus h hg hr hq ⟨by simpa using hm,he⟩
  exact r.no_plus h hg hr hq ⟨by simpa using hm,he⟩

end Chambers.Wheel.Rail