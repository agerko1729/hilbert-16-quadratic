import WeakExterior261

/-! Lower bounds for the exterior cycles, both at the marked
equilibrium and at all other equilibria. -/
open Function Filter Set
open scoped Topology BigOperators
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
open FourCycles.Confinement.Hopf (localNest)
variable {f : Coeff} {p : Plane} {O : Set Plane} {m : ℕ}

theorem nest_in (hn : ¬neutral f) (hO : IsOpen O) (ho : ∀ G ∈ (field f).nest p, G ⊆ O) :
    ∀ᶠ v : Mark in 𝓝 (f,p), vel v.1 v.2=0 →
      ((field f).nest p).encard ≤ ((field v.1).cyclesIn v.2 O).encard := by
  by_cases hp : occupied f p
  swap
  · have he : (field f).nest p = ∅ := Set.not_nonempty_iff_eq_empty.mp hp
    simp [he]
  have hinc : (field f).nest p ⊆ (field f).cyclesIn p O :=
    fun G h => ⟨⟨h,Return.orbit_hyperbolic hn h.1.1⟩,ho G h⟩
  obtain ⟨e⟩ := FourCycles.Retention.continuation (occupied_good hp)
  obtain ⟨n,hn⟩ := (nest_finite f p).exists_encard_eq_coe
  have hh := FourCycles.Retention.persists_in e hO (hn.ge.trans (encard_mono hinc))
  have hlim : Tendsto (fun v : Coeff × Plane => FourCycles.Flow.coefficients (field v.1))
      (𝓝 (f,p)) (𝓝 (FourCycles.Flow.coefficients (field f))) :=
    (physical_params.comp continuous_fst).tendsto _
  filter_upwards [hlim.eventually hh,hlim.eventually e.unique,
    (continuous_snd.tendsto (f,p)).eventually (e.openU.mem_nhds e.memU)] with v hv he hq hh
  have hzero : (field v.1).eval v.2 = 0 := (field_eval _ _).trans hh
  rw [←(he v.2 hq).1 hzero, FourCycles.Flow.field_coefficients] at hv
  rw [hn]
  exact hv

theorem nest_more (hn : ¬neutral f) (p : Plane) :
    ∃ R > (0:ℝ), ∀ᶠ v : Mark in 𝓝 (f,p), vel v.1 v.2=0 →
      ((field f).nest p).encard+(localNest (field v.1) v.2 R).encard ≤ ((field v.1).nest v.2).encard := by
  let A := (field f).nest p
  have : Finite A := (nest_finite f p).to_subtype
  have he : ∀ᶠ q in 𝓝 p, ∀ G : A, q ∉ G.val := by
    apply eventually_all.mpr
    intro G
    exact (FourCycles.Rotation.compact_orbit G.2.1.1).isClosed.isOpen_compl.mem_nhds G.2.2.2.1
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp he
  let O := (Metric.closedBall p (r/2))ᶜ
  have ho : ∀ G ∈ A, G ⊆ O := by
    rintro G hG q hq hbad
    exact hR (show q ∈ Metric.ball p r from lt_of_le_of_lt hbad (half_lt_self hr)) ⟨G,hG⟩ hq
  have hh := nest_in hn Metric.isClosed_closedBall.isOpen_compl ho
  refine ⟨r/4,by positivity,?_⟩
  filter_upwards [hh,(continuous_snd.tendsto (f,p)).eventually
    (Metric.ball_mem_nhds p (by positivity : 0<r/4))] with w hw hnear hz
  let C := (field w.1).cyclesIn w.2 O
  let B := localNest (field w.1) w.2 (r/4)
  have hd : Disjoint C B := by
    apply Set.disjoint_left.mpr
    intro G hG hG'
    have hnon : G.Nonempty := by obtain ⟨z,_,_,_,rfl⟩ := hG.1.1.1.1; exact range_nonempty _
    obtain ⟨x,hx⟩ := hnon
    apply hG.2 hx
    have h₁ : dist x w.2 < r/4 := hG'.2 hx
    change dist w.2 p < r/4 at hnear
    exact (dist_triangle x w.2 p).trans (by linarith)
  have hsub : C ∪ B ⊆ (field w.1).nest w.2 := union_subset (fun _ h => h.1.1) (fun _ h => h.1.1)
  have hs := encard_mono hsub
  rw [encard_union_eq hd] at hs
  exact (add_le_add (hw hz) le_rfl).trans hs

theorem SimpleMark.rest (hc : SimpleMark f p) :
    ∀ᶠ w in 𝓝 (f,p), vel w.1 w.2=0 →
      (field f).cycles.ncard + ((field w.1).nest w.2).ncard ≤
        (field w.1).cycles.ncard + ((field f).nest p).ncard := by
  classical
  have hl := leading_of_good_infinity hc.infinite
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hc.simple
  have hfz := Zeros.finite hl hc.simple
  let S := hfz.toFinset
  have he : (S : Set Plane) = zeros f := hfz.coe_toFinset
  have hp : p ∈ S := hfz.mem_toFinset.mpr hc.zero
  have hk (q : Plane) (hq : q ∈ S) :
      ∀ᶠ g in 𝓝 f, ((field f).nest q).ncard ≤ ((field g).nest (b q g)).ncard := by
    have bran := hb q (hfz.mem_toFinset.mp hq)
    have ht : Tendsto (fun g => (g,b q g)) (𝓝 f) (𝓝 (f,q)) := by
      simpa only [id_eq,bran.start] using (continuousAt_id.prodMk bran.continuous).tendsto
    have hk := nest_in (p:=q) hc.hyperbolic isOpen_univ (fun _ _ => subset_univ _)
    filter_upwards [ht.eventually hk,bran.solves] with g hg hg'
    have hsub : (field g).cyclesIn (b q g) univ ⊆ (field g).nest (b q g) := fun _ h => h.1.1
    have h := (hg hg').trans (encard_mono hsub)
    rw [←(nest_finite f q).cast_ncard_eq,←(nest_finite g _).cast_ncard_eq] at h
    exact_mod_cast h
  have hall := hbij.and ((Finset.eventually_all S).2 hk)
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually hall,(hb _ hc.zero).unique] with w hw heq hz
  obtain ⟨hg,hk⟩ := hw
  rw [←heq hz]
  have ha : (field f).cycles.ncard = ∑ q ∈ S, ((field f).nest q).ncard :=
    sum_nests f S id (by rw [he]; exact bijOn_id _)
  have hh : (field w.1).cycles.ncard = ∑ q ∈ S, ((field w.1).nest (b q w.1)).ncard :=
    sum_nests w.1 S (fun q => b q w.1) (by rwa [he])
  have hs : ∑ q ∈ S.erase p, ((field f).nest q).ncard ≤ ∑ q ∈ S.erase p, ((field w.1).nest (b q w.1)).ncard :=
    Finset.sum_le_sum (fun q hq => hk q (Finset.mem_of_mem_erase hq))
  rw [←Finset.add_sum_erase _ _ hp] at ha hh
  omega

end Chambers.Hopf
