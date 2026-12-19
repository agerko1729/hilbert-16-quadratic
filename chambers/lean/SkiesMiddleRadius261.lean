import SkiesMiddleBound261

/-! The central finite-sector inequalities persist for a
nearby marked zero. This includes radial perturbations
of a centered focus. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
open Offset (Raw)
variable {f g : Coeff} {p q r : Plane} {w : Data}

theorem PosB.near {ι : Type*} {l : Filter ι} {u : ι → Plane} {F : ι → Coeff}
    (h : PosB f p q r) (he : distB f p q r≠0) (hu : Tendsto u l (𝓝 q)) (hg : Tendsto F l (𝓝 f)) :
    ∀ᶠ t in l, vel (F t) (u t)=0 → ∃ a b, PosB (F t) a (u t) b ∧
      (negB f p q r<0→negB (F t) a (u t) b<0) := by
  have branch (x : Plane) (hx : x∈marks f) : ∃ a : ι → Plane,
      Tendsto a l (𝓝 x) ∧ ∀ᶠ t in l, a t∈marks (F t) := by
    obtain ⟨a,ha⟩ := Zeros.branch_exists hx.1 hx.2.ne'
    have hh : Tendsto (a ∘ F) l (𝓝 x) := ha.start ▸ ha.continuous.tendsto.comp hg
    refine ⟨_,hh,?_⟩
    filter_upwards [hg.eventually ha.solves,
      ((Zeros.det_continuous.tendsto (f,x)).comp (hg.prodMk_nhds hh)).eventually (lt_mem_nhds hx.2)] with t h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨a,ha,hA⟩ := branch p h.1.first
  obtain ⟨b,hb,hB⟩ := branch r h.1.third
  have hd := ((Zeros.det_continuous.tendsto (f,q)).comp (hg.prodMk_nhds hu)).eventually (lt_mem_nhds h.1.second.2)
  have hh (j : Fin 12) : Tendsto (fun t => F t j) l (𝓝 (f j)) := ((continuous_apply j).tendsto _).comp hg
  have hp := (continuous_fst.tendsto p).comp ha
  have hq := (continuous_fst.tendsto q).comp hu
  have hr := (continuous_fst.tendsto r).comp hb
  have hD : Tendsto (fun t=>distB (F t) (a t) (u t) (b t)) l (𝓝 (distB f p q r)) :=
    ((((hh 1).div (hh 3) (zero_lt_one.trans h.1.k).ne').add hp).add hq).add hr
  have hS : Tendsto (fun t=>signB (F t) (a t) (u t) (b t)) l (𝓝 (signB f p q r)) :=
    ((hh 3).neg.mul hq).sub (((hh 3).sub_const 1).mul hD)
  have hT : ∀ᶠ t in l,negB f p q r<0→negB (F t) (a t) (u t) (b t)<0 := by
    by_cases ht : negB f p q r<0
    swap;exact Eventually.of_forall fun _ hh=>(ht hh).elim
    have hh' : Tendsto (fun t=>negB (F t) (a t) (u t) (b t)) l (𝓝 (negB f p q r)) :=
      (Zeros.tr_continuous.tendsto _).comp (hg.prodMk_nhds (hD.neg.prodMk_nhds ((hh 6).div hD he)))
    exact (hh'.eventually (gt_mem_nhds ht)).mono fun _ hv _=>hv
  filter_upwards [hA,hB,hd,(hh 3).eventually (lt_mem_nhds h.1.k),(hh 5).eventually (gt_mem_nhds h.1.high),
    (hh 6).eventually (eventually_ne_nhds h.1.angle),hp.eventually_lt hq h.1.order,hq.eventually (gt_mem_nhds h.1.neg),
    hr.eventually (lt_mem_nhds h.1.pos),hS.eventually (lt_mem_nhds h.2),hT] with t hA hB hd hk hc hg he hl hr hs ht hz
  exact ⟨a t,b t,⟨⟨hk,hc,hg,hA,⟨hz,hd⟩,hB,he,hl,hr⟩,hs⟩,ht⟩

structure Radius (f : Coeff) (n : Prop) : Prop where
  ceiling : tr f 0≠0→Tests.Ceiling (field f) 0
  sink : tr f 0<0→Tests.Signed (field f) 0 (-1)
  source : n→0<tr f 0→Tests.Signed (field f) 0 1

theorem middle_near (h : PosB (Tests.unpack f).make p (Tests.shift f) r)
    (hd : distB (Tests.unpack f).make p (Tests.shift f) r≠0) :
    ∀ᶠ g in 𝓝 f, Tests.Normal g → Radius g (negB (Tests.unpack f).make p (Tests.shift f) r<0) := by
  have hu : Continuous Tests.shift := by unfold Tests.shift;fun_prop
  have hc : Continuous (fun g => (Tests.unpack g).make) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Tests.unpack,Raw.make] <;> fun_prop
  filter_upwards [h.near hd (hu.tendsto f) (hc.tendsto f)] with g hg he
  have hp := he.push.forward 0
  rw [he.zero,act_zero,zero_add] at hp
  obtain ⟨a,b,hh,hk⟩ := hg hp
  have hr : Rect (Tests.unpack g).make := by simp [Rect,Raw.make]
  have htrace := (he.push.eigenvalues 0).1
  rw [act_zero,zero_add] at htrace
  refine ⟨fun ht=>?_,fun ht=>?_,fun hn ht=>?_⟩
  · apply Tests.Ceiling.unpush he.push
    rw [act_zero,zero_add];exact hh.count hr (htrace.trans_ne ht)
  · apply signed_push he.push
    rw [act_zero,zero_add];exact hh.sink hr (htrace.trans_lt ht)
  apply signed_push he.push
  rw [act_zero,zero_add];exact hh.source hr (hk hn).le (ht.trans_eq htrace.symm)

def core (w : Data) := Tests.recenter w.original w.q
theorem normal (h : w.Roots) : Tests.Normal (core w) := Tests.normal (center_level h)
theorem move (h : w.Roots) : Pushes Id2 (-w.q) w.f (core w) := by
  rw [←h.orig_id]
  exact Tests.back (by rw [h.orig_id]; exact h.zn.2.1) (center_level h)
theorem track (h : w.Roots) : tr (core w) 0=tr w.f w.q ∧ det (core w) 0=det w.f w.q := by
  simpa only [act_id,add_neg_cancel] using (move h).eigenvalues w.q
theorem core_near (h : w.Roots) (hu : 0<test w) :
    ∀ᶠ g in 𝓝 (core w), Tests.Normal g → Radius g (tr w.f w.s<0) := by
  have he : (Tests.unpack (core w)).make=w.f := by
    rw [core,Tests.pack (by rw [h.orig_id];exact h.zn.2.1),h.orig_id]
  have hf : Tests.shift (core w)=w.q := rfl
  have hh := @middle_near (core w) w.p w.r
  rw [he,hf,start_dist h,start_neg h] at hh
  exact hh ⟨three h,by rwa [start_sign h]⟩ (h.hC.trans h.hB).ne'

end Chambers.Skies.Median