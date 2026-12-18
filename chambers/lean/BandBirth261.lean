import SaturatedOrder261

/-! Saturated splitting at a weak focus. A positive launch in
each alternating band gives a distinct orbit. Negative launches
on the same orbits supply all remaining roots of the signed gap. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F : Field} {a : Plane} {n : ℕ} {ε : ℝ}

def localNest (F : Field) (a : Plane) (ε : ℝ) :=
  {G ∈ F.hyperbolicNest a | G ⊆ Metric.ball a ε}

theorem band_birth (P : LyapOrder F a (2*n)) (h : ZeroTrace F a)
    (hz : F.eval a = 0) (he : 0 < ε) :
    ∃ L > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a), (Flow.field d.1).eval d.2 = 0 →
      (∀ x ∈ Ioo 0 L, HasRay (Flow.field d.1) d.2 x) ∧
      (∀ r < L, ∀ s, Bands (delta (Flow.field d.1) d.2) n s r →
        (n:ℕ∞) ≤ (localNest (Flow.field d.1) d.2 ε).encard) := by
  classical
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨R,hR,hR'⟩ := enclosed h hz
  obtain ⟨Q,hQ,hQ'⟩ := two_sides H h
  obtain ⟨u,hu,hu'⟩ := uniform_simple (Signed.gap_analytic H) (P.order h H)
  let ρ := min (min R Q) (min ε u)
  have hρ : 0 < ρ := lt_min (lt_min hR hQ) (lt_min he hu)
  have hrR : ρ ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrQ : ρ ≤ Q := (min_le_left _ _).trans (min_le_right _ _)
  have hre : ρ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hru : ρ ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L,hL,hnear⟩ := prod_radius ((hasRay H h).and
    ((Signed.physical H).and (track H h hρ)))
  refine ⟨L,hL,?_⟩
  filter_upwards [hnear,hR',hQ',hu'] with d hd hR' hQ' hu' heq
  let B := Flow.field d.1
  let b := d.2
  let v := fun r => Signed.gap H (d,r)
  have near (x) (hx : x ∈ Ioo 0 L) := hd x (by simpa [abs_of_pos hx.1] using hx.2)
  have ray (x) (hx : x ∈ Ioo 0 L) := (near x hx).1 heq hx.1
  have eqn (x) (hx : x ∈ Ioo 0 L) : delta B b x = x * v x := (near x hx).2.1 hx.1 heq
  refine ⟨ray,?_⟩
  intro r hr s hb
  have hc : ContinuousOn (delta B b) (Ioc 0 r) := by
    intro x hx
    exact (((ray _ ⟨hx.1,hx.2.trans_lt hr⟩).regular heq).1.continuousAt.sub
      continuousAt_id).continuousWithinAt
  obtain ⟨S,hS,hs⟩ := hb.roots hc
  let x := S.orderEmbOfCardLe hS.ge
  have hx (i : Fin n) := hs _ (S.orderEmbOfCardLe_mem hS.ge i)
  have hrx (i : Fin n) : x i ∈ Ioo 0 L := ⟨(hx i).1.1,(hx i).1.2.trans hr⟩
  have he' (i : Fin n) : v (x i) = 0 :=
    (mul_eq_zero.mp ((eqn _ (hrx i)).symm.trans (hx i).2)).resolve_left (hrx i).1.ne'
  have ho (i : Fin n) := (ray _ (hrx i)).orbit heq (sub_eq_zero.mp (hx i).2)
  choose Γ hΓ hP using ho
  have hm (i : Fin n) : launch b (x i) ∈ Γ i := ((hΓ i).symm.subset (mem_singleton _)).1
  have hball (i : Fin n) : Γ i ⊆ Metric.ball b ρ :=
    ((near _ (hrx i)).2.2 heq _ (hP i).periodic (hm i)).2
      ((root_iff H d (hrx i).1.ne').1 (he' i))
  have hsur (i : Fin n) := hR' heq _ (hP i).periodic ((hball i).trans (Metric.ball_subset_ball hrR))
  have hi : Injective Γ := by
    intro i j he
    apply x.injective
    apply launch_injective b
    apply singleton_injective
    exact (hΓ i).symm.trans (he ▸ hΓ j)
  have hopen (i : Fin n) : ∃ y, y < 0 ∧ launch b y ∈ Γ i ∧ v y = 0 := by
    obtain ⟨y,_,hy,_,hy',_,hz,_⟩ :=
      hQ' heq _ (hP i).periodic (hsur i) ((hball i).trans (Metric.ball_subset_ball hrQ))
    exact ⟨y,hy,hy',hz⟩
  choose y hy hm' he'' using hopen
  let z (p : Fin n × Bool) := if p.2 then x p.1 else y p.1
  have hz (p : Fin n × Bool) : launch b (z p) ∈ Γ p.1 ∧ v (z p) = 0 := by
    rcases p with ⟨i,(_|_)⟩
    · exact ⟨hm' i,he'' i⟩
    · exact ⟨hm i,he' i⟩
  have hinj : Injective z := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    have hh : launch b (z (i,k)) ∈ Γ j := by rw [he]; exact (hz (j,l)).1
    have eq : i = j := hi ((hP i).periodic.eq_of_mem (hP j).periodic (hz (i,k)).1 hh)
    subst j
    cases k <;> cases l <;> first | rfl | simp [z] at he; linarith [hy i,(hrx i).1]
  let T := Finset.univ.image z
  have ht : T.card = 2*n := by
    rw [show T.card = (Finset.univ : Finset (Fin n × Bool)).card from
      Finset.card_image_of_injective _ hinj]
    simp [mul_comm]
  have hsimple : ∀ w ∈ T, deriv v w ≠ 0 := by
    apply hu' _ ht
    intro w hw
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hw
    have ht := hball p.1 (hz p).1
    rw [Metric.mem_ball,launch_dist] at ht
    exact ⟨ht.trans_le hru,(hz p).2⟩
  have hab (i : Fin n) : Γ i ∈ localNest B b ε := by
    have hh := hsimple (x i) (Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,rfl⟩)
    have he : delta B b =ᶠ[𝓝 (x i)] fun t => t * v t := by
      filter_upwards [isOpen_Ioo.mem_nhds (hrx i)] with t ht
      exact eqn t ht
    have hv := ((hasDerivAt_id' (x i)).fun_mul (differentiableAt_of_deriv_ne_zero hh).hasDerivAt)
    have hder : deriv (delta B b) (x i) ≠ 0 := by
      rw [he.deriv_eq,hv.deriv,he' i,mul_zero,zero_add]
      exact mul_ne_zero (hrx i).1.ne' hh
    rw [delta_eq (ray _ (hrx i)) heq,sub_ne_zero] at hder
    have hyp : B.hyperbolic (Γ i) := ⟨_,_,hP i,hder⟩
    exact ⟨⟨⟨hyperbolic_cycle hyp,heq,hsur i⟩,hyp⟩,(hball i).trans (Metric.ball_subset_ball hre)⟩
  simpa using hi.encard_range.symm.le.trans (encard_mono (range_subset_iff.mpr hab))

end FourCycles.Confinement.Hopf
