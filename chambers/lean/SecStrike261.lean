import SecPegReturn261

/-! Signs of the first return at the old radius after
strict rotation. Only the segment up to the hit is used. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {z v : ℝ → Plane} {a b : ℝ}

theorem Guard.arc_enter (h : Guard f K) (hab : a<b)
    (hd : ∀ t∈Icc a b, HasDerivAt z (v t) t)
    (hv : ∀ t∈Icc a b, z t∈rim K → 0<wedge (vel f (z t)) (v t))
    (ha : z a∈closure (inner K)) : z b∈inner K := by
  have hs : ∃ c∈Icc a b, z c∈inner K := by
    rcases h.closure_cases ha with h'|h'
    · exact ⟨a,⟨le_rfl,hab.le⟩,h'⟩
    have ha : a∈Icc a b := ⟨le_rfl,hab.le⟩
    have hnear : ∀ᶠ u in 𝓝[>] a, u∈Ioo a b := Ioo_mem_nhdsGT hab
    obtain ⟨u,hu,hu'⟩ := (hnear.and
      (h.curve_future (hd _ ha) h' (hv _ ha h'))).exists
    exact ⟨u,⟨hu.1.le,hu.2.le⟩,hu'⟩
  obtain ⟨c,hc,hc'⟩ := hs
  by_contra hn
  let S := Icc c b ∩ z ⁻¹' (inner K)ᶜ
  have hsub : Icc c b⊆Icc a b := fun t ht => ⟨hc.1.trans ht.1,ht.2⟩
  have hz : ContinuousOn z (Icc c b) := fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  have hclosed : IsClosed S := hz.preimage_isClosed_of_isClosed isClosed_Icc (inner_open h.finiteSize.isClosed).isClosed_compl
  obtain ⟨t,⟨ht,hm⟩,hl⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
    ⟨b,⟨hc.2,le_rfl⟩,hn⟩
  have ha : c<t := ht.1.lt_of_ne (by rintro rfl;exact hm hc')
  have hu : ∀ᶠ s in 𝓝[<] t, z s∈closure (inner K) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    apply subset_closure
    by_contra hn
    exact hs.2.not_ge (hl ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,hn⟩)
  have hh := hd _ (hsub ht)
  have hj := isClosed_closure.mem_of_tendsto (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hu
  have hk := (h.closure_cases hj).resolve_left hm
  obtain ⟨s,hs,hn⟩ := (hu.and (h.curve_enter hh hk (hv _ (hsub ht) hk))).exists
  exact hn hs

end Chambers.Wheel

namespace Chambers.SecPair.Route
open Chambers.Affine Wheel
variable {L : Route} {t s x y : ℝ} {K : Set Plane}

theorem Crossing.left (h : L.Crossing t x K) (hs : s∈L.interval) (hlo : s<t) (he : L.hit s x y) :
    y<x := by
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  have h₃ := (L.turn _ hs _ h.ht hlo).enters h.regular
  have hi : peg y∈inner K := by
    rw [←h₁]
    apply h.guard.arc_enter hT (v:=fun u => (field (L.F s)).eval (z u)) hd
    · intro u _ hu;rw [field_eval];exact h₃ _ hu
    rw [h₀];exact Guard.rim_closure h.rim
  apply (div_lt_one h.positive).mp
  apply inner_lt h.rim.1
  rwa [peg_scale,div_mul_cancel₀ _ h.positive.ne']

theorem Crossing.right (h : L.Crossing t x K) (hs : s∈L.interval) (hhi : t<s)
    (he : L.hit s x y) (hy : 0<y) : x<y := by
  by_contra! hn
  have ha : peg y∈closure (inner K) := by
    rcases hn.eq_or_lt with rfl|hn
    · exact Guard.rim_closure h.rim
    exact subset_closure (peg_lt h.rim hy hn)
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  let w := fun u => z (T-u)
  have h' : ∀ u∈Icc 0 T, HasDerivAt w (-vel (L.F s) (w u)) u := by
    intro u hu
    have he := (hd (T-u) ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩).scomp u ((hasDerivAt_id' u).const_sub T)
    rw [neg_one_smul,field_eval] at he
    exact he
  have h₃ := (L.turn _ h.ht _ hs hhi).beyond h.regular
  have hp : w T∈inner K := by
    apply h.guard.arc_enter hT h'
    · intro u _ hu
      rw [show wedge (vel (L.F t) (w u)) (-vel (L.F s) (w u))=wedge (vel (L.F s) (w u)) (vel (L.F t) (w u)) by simp [wedge];ring]
      exact h₃ _ hu
    simpa [w,h₁] using ha
  simp only [w,sub_self,h₀] at hp
  exact inner_ne hp h.rim.1

end Chambers.SecPair.Route
