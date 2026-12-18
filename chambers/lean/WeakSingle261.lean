import RadialNoPair261

/-! Matching weak and saddle signs exclude both periodic
orbits and saddle circuits. The same conclusion holds at a
weak attractor approached by a one-cycle chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane}

structure Weak (f : Coeff) : Prop where
  sole : Sole f
  trace : tr f 0=0
  rotor : Rotor f
  inf : ¬badInfinity f
  nodal : leadingTag f=0
  unique : angularTag f=1

theorem Endpoint.weak (h : Endpoint f) : Weak f :=
  ⟨h.sole,h.trace,h.rotor,h.inf,h.nodal,h.unique⟩

theorem Sole.network (hs : Sole f) (hr : Rotor f) (hi : ¬badInfinity f)
    (hl : leadingTag f ≠ 2) (hc : circuit f) : ∃ K, Guard f K ∧ Separate f K := by
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨p,K,hp,hfocus,hA,ha⟩ := anchored_network (N.interior hi hl) hs.simple hi hs.1 hs.2.1
  have he : p=0 := by
    by_contra hn
    rw [Focus,trace_jac,determinant_jac] at hfocus
    nlinarith only [hfocus,hs.2.2 p hp hn,sq_nonneg (tr f p)]
  subst p
  exact ⟨K,hA.guard hr hs.2.1,ha⟩

theorem Weak.no_guard (h : Weak f) (hl : Hopf.first f 0 < 0) (ht : Testable f)
    (hK : Guard f K) : False := by
  apply ht.eliminate hK h.sole h.trace.ge h.inf h.nodal h.unique
  apply Eventually.frequently
  filter_upwards [weak_birth h.sole.1 h.trace h.sole.2.1 (t:=2) (by linarith only [hl])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)] with d hd
  obtain ⟨G,hg,he⟩ := hd
  exact ⟨G,hg.1.1.1,he⟩

theorem Weak.clean_of_no_guard (h : Weak f) (he : ∀ K, ¬Guard f K) : Hopf.Clean f 0 := by
  refine ⟨h.sole.1,h.sole.2.1,h.trace,h.sole.simple,h.inf,?_,?_,?_⟩
  · intro hc
    obtain ⟨K,hK,_⟩ := h.sole.network h.rotor h.inf (by rw [h.nodal];norm_num) hc
    exact he K hK
  · intro z T hz
    have hG := hz.projects
    exact he _ (periodic_guard h.rotor h.sole.2.1 hG (h.sole.surrounds _ hG))
  intro q hq hd _
  by_contra hn;exact (h.sole.2.2 q hq hn).not_gt hd

theorem Weak.clean (h : Weak f) (hl : Hopf.first f 0 < 0) (ht : Testable f) : Hopf.Clean f 0 :=
  h.clean_of_no_guard fun _ hK => h.no_guard hl ht hK

theorem Weak.matched (h : Weak f) (hl : Hopf.first f 0 < 0) (ht : falling f) : Hopf.Clean f 0 :=
  h.clean hl (ht.testable h.sole h.inf)

theorem Weak.arrived (h : Weak g) (hl : Hopf.first g 0 < 0) (ha : Hopf.approaches f g)
    (ho : (field f).cycles.encard ≤ 1) : Hopf.Clean g 0 :=
  h.clean hl (approached_testable ha ho)

theorem clean_available (h : Hopf.Clean f 0) (hl : Hopf.first f 0 < 0) : Hopf.available f := by
  have he := h.near (Hopf.cubic h.zero h.trace h.positive hl.ne)
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [ht.eventually he] with g hh hg
  exact ((hh hg.1).2 (mul_neg_of_pos_of_neg hg.2 hl)).1

theorem Testable.no_circuit (h : Testable f) (hs : Sole f) (hr : Rotor f)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1) (ht : 0≤tr f 0)
    (hb : ((field f).hyperbolicNest 0).Nonempty) : ¬circuit f := by
  intro hc
  obtain ⟨K,hK,hsep⟩ := hs.network hr hi (by rw [hl];norm_num) hc
  apply h.eliminate hK hs ht hi hl ha
  obtain ⟨G,⟨⟨hg,_,hs'⟩,he⟩⟩ := hb
  obtain ⟨_,_,_,hh⟩ := Capture.uniform he hg.1 (inner_open hK.finiteSize.isClosed)
    (hK.enclosed hsep hs.2.1 hg.1 hs')
  apply Eventually.frequently
  filter_upwards [((physical_params.tendsto f).comp (bias_limit f 2)).eventually hh] with t ht
  simp only [Function.comp_apply,FourCycles.Flow.field_coefficients] at ht
  obtain ⟨J,hj,_,hx,_⟩ := ht
  exact ⟨J,hj.1,hx⟩

end Chambers.Node.Elliptic
