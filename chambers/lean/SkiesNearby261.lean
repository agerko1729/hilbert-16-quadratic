import SkiesThree261
import TestSafe261

/-! Under small radial detunings the centered west field still
has the west signed test after a translation of the axes. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
open Offset (Raw)
variable {f : Coeff} {p q r : Plane}

theorem Three.near {ι : Type*} {l : Filter ι} {u : ι → Plane} {F : ι → Coeff}
    (h : Three f p q r) (hu : Tendsto u l (𝓝 p)) (hg : Tendsto F l (𝓝 f)) :
    ∀ᶠ t in l, vel (F t) (u t)=0 → ∃ a b, Three (F t) (u t) a b := by
  have branch (x : Plane) (hx : x∈marks f) : ∃ a : ι → Plane,
      Tendsto a l (𝓝 x) ∧ ∀ᶠ t in l, a t∈marks (F t) := by
    obtain ⟨a,ha⟩ := Zeros.branch_exists hx.1 hx.2.ne'
    have hh : Tendsto (a ∘ F) l (𝓝 x) := ha.start ▸ ha.continuous.tendsto.comp hg
    refine ⟨_,hh,?_⟩
    filter_upwards [hg.eventually ha.solves,
      ((Zeros.det_continuous.tendsto (f,x)).comp (hg.prodMk_nhds hh)).eventually (lt_mem_nhds hx.2)] with t h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨a,ha,hA⟩ := branch q h.second
  obtain ⟨b,hb,hB⟩ := branch r h.third
  have hd := ((Zeros.det_continuous.tendsto (f,p)).comp (hg.prodMk_nhds hu)).eventually (lt_mem_nhds h.first.2)
  have hh (j : Fin 12) : Tendsto (fun t => F t j) l (𝓝 (f j)) := ((continuous_apply j).tendsto _).comp hg
  have hq := (continuous_fst.tendsto q).comp ha
  have he := ((continuous_fst.tendsto p).comp hu).eventually_lt hq h.order
  filter_upwards [hA,hB,hd,(hh 3).eventually (lt_mem_nhds h.k),(hh 5).eventually (gt_mem_nhds h.high),
    (hh 6).eventually (eventually_ne_nhds h.angle),he,hq.eventually (gt_mem_nhds h.neg),
    ((continuous_fst.tendsto r).comp hb).eventually (lt_mem_nhds h.pos)] with t hA hB hd hk hc hg he hl hr hz
  exact ⟨a t,b t,hk,hc,hg,⟨hz,hd⟩,hA,hB,he,hl,hr⟩

theorem normal_near (h : Three (Tests.unpack f).make (Tests.shift f) q r) :
    ∀ᶠ g in 𝓝 f, Tests.Normal g → Tests.Signed (field g) 0 (-1) := by
  have hu : Continuous Tests.shift := by unfold Tests.shift;fun_prop
  have hc : Continuous (fun g => (Tests.unpack g).make) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Tests.unpack,Raw.make] <;> fun_prop
  filter_upwards [h.near (hu.tendsto f) (hc.tendsto f)] with g hg he
  have hp := he.push.forward 0
  rw [he.zero,act_zero,zero_add] at hp
  obtain ⟨a,b,hh⟩ := hg hp
  have hr : Rect (Tests.unpack g).make := by simp [Rect,Raw.make]
  apply signed_push he.push
  rw [act_zero,zero_add];exact (hh.test hr).1

theorem normal_safe (hn : Tests.Normal f) (h : Three (Tests.unpack f).make (Tests.shift f) q r)
    (hi : ¬badInfinity f) (hs : SimpleZeros f) (ht : tr f 0 < 0) (hd : 0 < det f 0)
    (hr : Rotor f) (hp : Tests.Present (field f) 0) : Safe f 0 := by
  have hnear := normal_near h
  have hsig := hnear.self_of_nhds hn
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f (-d)) := by
    filter_upwards [(bias_limit f (-1)).eventually hnear] with d he
    rw [neg_one_mul] at he
    exact unique_of_signed (hn.biased (-d)).zero (he (hn.biased (-d)))
  obtain ⟨G,hG,hm⟩ := hp.resolve_left (by rw [field_trace];exact ht.ne)
  intro K hK he
  exact (hK.guard hr hd).obstruction he (leading_of_good_infinity hi) hs hd ht.le hu
    (.inl ⟨G,hsig.member ((field_eval _ _).trans hr.base) hG hm⟩)

end Chambers.Skies
