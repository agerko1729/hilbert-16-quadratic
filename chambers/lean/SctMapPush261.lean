import SctMapExit261

/-! Non-strict orientation comparisons under an angle
    map exclude every later guard, including one that
    goes through a saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.AngleMap
open Chambers.Affine Lift
open Node.Elliptic (Sole)
variable {L : AngleMap} {f g k : Coeff} {K H : Set Plane} {d : ℝ}

theorem push_orbit (h : Guard g K) (hr : Rotor f) (hs0 : Sole f) (b : Guard k H) (he : L.exits f g K) (hp : L.pushes f K) (hi : Enters f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : L.R q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let S := (L.disk K ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,((L.compact h.compact_inner).inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : Chambers.compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) := subset_closure (he.run h hT hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_enter hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.backward hf hT hw hu
  exact ⟨G,hg,fun _ hx => (hG hx).1.2,hs0.surrounds _ hg⟩


structure Order (L : AngleMap) (f g : Coeff) : Prop where
  wedge : ∀ p,p≠0 → 0≤Affine.wedge (fderiv ℝ L.R p (vel f p)) (vel g (L.R p))
  zero : ∀ p,p≠0 → vel g (L.R p)=0 → vel f p=0

theorem Order.strict (h : L.Order f g) (hd : 0<d) {p : Plane} (hn : p≠0) (hs : 0<spin g (L.R p)) :
    0<Affine.wedge (fderiv ℝ L.R p (vel (bias f d) p)) (vel g (L.R p)) := by
  rw [bias_vel,map_add,map_smul,L.linear _ hn]
  have hh:= h.wedge _ hn
  have he := mul_pos hd hs
  unfold spin Affine.wedge at he
  unfold Affine.wedge at hh ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [hh,he]

theorem Order.exits (h : L.Order f g) (hg : Guard g K) (hd : 0<d) : L.exits (bias f d) g K := by
  intro p hp
  rcases hg.moving hp with hs|hs
  · left; exact h.strict hd (L.boundary_ne hg hp) hs
  right;exact ⟨hs,d,hd,by rw [bias_vel,h.zero _ (L.boundary_ne hg hp) hs,zero_add]⟩

theorem Order.push (h : L.Order f g) (hg : Guard g K) (hd : 0<d) : L.pushes (bias f d) K := by
  intro p hp hn s hv
  by_cases hz : vel g (L.R p)=0
  · rw [bias_vel,h.zero _ hn hz,zero_add] at hv
    exact (smul_left_injective ℝ hn hv) ▸ hd
  have hs : 0<spin g (L.R p) := by
    rcases hg.closure_cases hp with hp|hp
    · exact hg.positive hp (L.Rne hn)
    exact (hg.moving hp).resolve_right hz
  have hw:= h.strict hd hn hs
  rw [hv,map_smul,L.linear _ hn,wedge_scale₁] at hw
  exact pos_of_mul_pos_left hw hs.le

theorem Order.two (h : L.Order f g) (hg : Guard g K) (hd : 0<d)
    (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H) (hs : H ⊆ L.R ⁻¹' inner K)
    (hr : Rotor f) (ht : 0<tr (bias f d) 0) (hv : Sole (bias f d)) (hl : (zeros (bias f d)).Finite) :
    ¬noPair (bias f d) := by
  have hi : Out (bias f (2*d)) (bias f d) H := by
    intro p _
    refine ⟨d,hd,?_⟩
    rw [bias_vel,bias_vel,add_assoc,←add_smul,two_mul]
  have hs' := hr.biased d
  have hu := hi.enters hf he
  obtain ⟨G,hG,hG',ha⟩ := hf.pull_orbit hs' hu (hi.pull hf he) ht hv.2.1 hl
  obtain ⟨r,_,hp⟩ := hf.point (show ((1,0):Plane)≠0 by simp)
  have hx : 0 < spin (bias f d) (r • (1,0)) := by
    rw [bias_spin,←bias_spin f (2*d)]
    exact (hf.moving hp).resolve_right (he _ hp)
  obtain ⟨J,hJ,hJ',hb⟩ := push_orbit hg hs' hv hf (h.exits hg hd) (h.push hg hd) hu hl
    (hs hp.1) (fun h => inner_ne h hp.1) hx
  intro hn
  have hq := hn ⟨hG,ha⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

theorem Order.noGuard (h : L.Order f g) (hh : Sole f)
    (hf : Hopf.Clean f 0) (ha : Hopf.first f 0<0) (hr : Rotor f) : ¬Guard g K := by
  intro hK
  have hl := nearby (leading_of_good_infinity hf.infinite) hf.simple hf.positive
  have he := hf.near (Hopf.cubic hf.zero hf.trace hf.positive ha.ne)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d) := by
    have ht := ((bias_limit f 1).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
    simp only [one_mul] at ht
    filter_upwards [ht,self_mem_nhdsWithin] with d hh hd
    have hs : 0<tr (bias f d) 0 := by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd
    obtain ⟨hu,hv⟩ := (hh (hr.biased d).base).2 (mul_neg_of_pos_of_neg hs ha)
    exact (noPair_near hu (hr.biased d).base (le_of_eq (congrArg Prod.snd hv))).self_of_nhds (hr.biased d).base
  have hv := weak_birth hf.zero hf.trace hf.positive (t:=2) (by linarith only [ha])
    (L.contR.continuousAt.preimage_mem_nhds ((inner_open hK.finiteSize.isClosed).mem_nhds (L.R0.symm ▸ hK.origin)))
  obtain ⟨d,hd,hn,⟨⟨hs,_⟩,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and (hm.and (((bias_limit f 1).eventually (hl.and (hh.near (leading_of_good_infinity hf.infinite)))).and
      (((bias_limit f 2).eventually hl).and hv)))).exists
  rw [one_mul] at hs he
  exact h.two hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd) (he (hr.biased _).base) hs hn

end Chambers.Wheel.AngleMap
