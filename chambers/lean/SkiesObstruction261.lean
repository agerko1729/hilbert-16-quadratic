import SkiesAnnular261
import EllipticForce261

/-! A mixed circuit and a repelling cycle cannot coexist if a
strict turn at the uncapped ends preserves the one-cycle bound. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel
open Tests (Signed)
variable {f g : Coeff} {m : Plane} {K G : Set Plane}

theorem signed_push {M : Matrix2} {v : Plane} {s : ℝ} (a : Pushes M v f g)
    (h : Signed (field g) (act M m+v) s) : Signed (field f) m s := by
  let u := a.conjugacy
  have hc : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 (fun z => act M z+v);unfold act;fun_prop
  have he : (field g).trace (u.map m)=u.scale*(field f).trace m := by
    rw [field_trace,field_trace]
    change tr g (act M m+v)=1*tr f m
    rw [(a.eigenvalues m).1,one_mul]
  have ha := h.pull u hc he
  change Signed (field f) m (s*1) at ha
  rwa [mul_one] at ha

theorem signed_rev {s : ℝ} (h : Signed (field (-f)) m s) : Signed (field f) m (-s) := by
  let u := clockChange f (-1) (by norm_num)
  have hc : ContDiff ℝ 3 u.map := contDiff_id
  have he : (field ((-1:ℝ) • f)).trace (u.map m)=u.scale*(field f).trace m := by
    change (field ((-1:ℝ) • f)).trace m= -1*(field f).trace m
    rw [neg_one_smul,field_trace,field_trace,Node.neg_tr,neg_one_mul]
  rw [←neg_one_smul ℝ f] at h
  have ha := h.pull u hc he
  change Signed (field f) m (s*(-1)) at ha
  rwa [mul_neg_one] at ha


theorem signed_shift {s : ℝ} (h : Signed (field f) m s) : Signed (field (translated f m)) 0 s := by
  apply signed_push (push f m).inverse
  have hi : inv Id2=Id2 := by simp [Id2,inv,adj,determinant,wedge]
  simpa [hi,act_id] using h

theorem sole_near (hl : LeadingRegular f) (hs : SimpleZeros f)
    (h : ∀ p ∈ closure K, vel f p=0 → p=0) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → ∀ p ∈ closure K, vel g p=0 → p=0 := by
  obtain ⟨b,hb,hk⟩ := Zeros.exists_bijections hl hs
  have he : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, vel g 0=0 → b p g∈closure K → b p g=0 := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    rcases eq_or_ne p 0 with rfl|hn
    · have hh := (tendsto_id.prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually (hb 0 hp).unique
      exact hh.mono fun g hg hz _ => hg hz
    have hk : p ∈ (closure K)ᶜ := fun hh => hn (h p hh hp)
    have hr := (hb p hp).continuous.tendsto
    rw [(hb p hp).start] at hr
    exact (hr.eventually (isClosed_closure.isOpen_compl.mem_nhds hk)).mono fun g hg _ hh => (hg hh).elim
  filter_upwards [hk,he] with g hg he hz p hp hh
  obtain ⟨q,hq,rfl⟩ := hg.2.2 hh
  exact he q hq hz hp

theorem moving (hG : (field f).PeriodicOrbit G) : ∀ p∈G, vel f p≠0 := by
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  rw [←lift_eq he]
  rintro _ ⟨t,rfl⟩;exact hz.toTrajectory.affine_moving (hz.interior t).ne'

theorem mixed_obstruction (h : Sweep g K) (hl : LeadingRegular g) (hs : SimpleZeros g)
    (ha : ∀ p∈closure (inner K), vel g p=0 → p=0) (ht : tr g 0 < 0) (hd : 0<det g 0)
    (he : G∈(field g).hyperbolicNest 0) (hg : G ⊆ inner K) {Q : ℝ → Coeff}
    (hc : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 g))
    (hv : ∀ᶠ t in 𝓝[>] (0:ℝ), Within (Q t) g K ∧ StrictEnd (Q t) g K ∧
      zeros g ⊆ zeros (Q t) ∧ noPair (Q t)) : False := by
  obtain ⟨_,_,_,hh⟩ := Capture.uniform he.2 he.1.1.1 (inner_open h.closed) hg
  have h₁ : Continuous (fun a : Coeff × ℝ => bias a.1 (-a.2)) := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [bias] <;> fun_prop
  have hu : Tendsto (fun t => bias (Q t) (-t)) (𝓝[>] (0:ℝ)) (𝓝 g) := by
    have hw := (h₁.tendsto (g,0)).comp (hc.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    simpa only [comp_def,neg_zero,bias_zero,id_eq] using hw
  have hw : ∀ᶠ f in 𝓝 g, tr f 0 < 0 := by
    have h : Continuous (fun f => tr f 0) := by unfold tr;fun_prop
    exact h.continuousAt.eventually_lt_const ht
  have hn := nearby hl hs hd
  have hsole := sole_near hl hs ha
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
    filter_upwards [hv,hc.eventually hw,hc.eventually hn,hc.eventually h.toRotor.near,
      hc.eventually hsole,hu.eventually hsole,hu.eventually hn,
      ((physical_params.tendsto g).comp hu).eventually hh,self_mem_nhdsWithin] with t hv ht hd hr ha hb hd' hh hpos
    simp only [comp_apply,FourCycles.Flow.field_coefficients] at hh
    obtain ⟨J,hj,_,hx,_⟩ := hh
    have hz : vel (Q t) 0=0 := hv.2.2.1 h.base
    have hr' := (hr hz).biased (-t)
    have ha' := h.center (hx.trans subset_closure) hj.1 (fun _ hm => hb hr'.base _ (subset_closure hm))
    have b := periodic_guard hr' hd'.2 hj.1 ha'
    exact contradiction h hv.1 hv.2.1 (hr hz) hd.1 (ha hz) hv.2.2.1 ht hd.2 hv.2.2.2 hpos b hx (moving hj.1)
  exact hf.exists.choose_spec

end Chambers.Skies
