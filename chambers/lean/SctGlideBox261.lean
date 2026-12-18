import SctGlideStep261

/-! A compact constraint set near the first-focus
    wall. The angular root need not be recorded
    during the minimization. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
variable {P : Base} {A σ τ : ℝ}

def erase (P : Base) : Base := (P.1,0)
def box (A σ τ : ℝ) := {P : Base | 0≤N P ∧ 1≤P.a ∧ P.a≤A ∧ σ≤hold S P ∧ τ≤hold negD P ∧
    0≤P.first ∧ P.z=0}
theorem closed_box : IsClosed (box A σ τ) :=
    (isClosed_le continuous_const cn).inter ((isClosed_le continuous_const ca).inter
      ((isClosed_le ca continuous_const).inter ((isClosed_le continuous_const (cont_hold cs)).inter
        ((isClosed_le continuous_const (cont_hold cd.neg)).inter
          ((isClosed_le continuous_const Base.cont_first).inter (isClosed_eq continuous_snd continuous_const))))))
theorem pos_hold {F : Base→ℝ} (h : 0<hold F P) : 0<F P :=
    pos_of_mul_pos_right h (Real.exp_pos _).le

theorem box_spec (hs : 0<σ) (ht : 0<τ) (hp : P∈box A σ τ) :
    0<P.a ∧ 0<S P ∧ P.d<0 :=
    ⟨zero_lt_one.trans_le hp.2.1,pos_hold (hs.trans_le hp.2.2.2.1),
      neg_pos.mp (pos_hold (ht.trans_le hp.2.2.2.2.1))⟩

theorem compact_box (hs : 0<σ) (ht : 0<τ) : IsCompact (box A σ τ) := by
  apply (isCompact_closedBall (0:Base) (2*A)).of_isClosed_subset closed_box
  intro P hp
  obtain ⟨ha,hS,hd⟩:=box_spec hs ht hp
  obtain ⟨hn,_,hh,_,_,hf,hz⟩:=hp
  have hg : SecWeak.Gap P.a P.b P.h:=⟨ha,sub_pos.mp hS⟩
  have hb:=hg.bpos
  have hA:=ha.trans_le hh
  unfold N at hn
  have hu : P.b≤A:=by linarith only [hn,hh,hb]
  have hk : 0<K P:=by unfold K;linarith only [hn,hb]
  have hv : P.h<P.d:=by
    rw [ell] at hf
    have he : K P*c P<0:=by linarith only [hf,mul_neg_of_pos_of_neg (show 0<1+P.b by positivity) hd]
    exact sub_neg.mp (neg_of_mul_neg_right he hk.le)
  have hH : -2*A<P.h:=by
    have he:=mul_le_mul hh hu hb.le hA.le
    by_contra! hr
    have hw : 2*A≤ -P.h:=by linarith only [hr]
    linarith only [hg.2,he,pow_le_pow_left₀ (show 0≤2*A by positivity) hw 2]
  rw [Metric.mem_closedBall,dist_zero_right]
  change max (max (max |P.a| |P.b|) (max |P.h| |P.d|)) |P.z|≤2*A
  rw [abs_of_pos ha,abs_of_pos hb,abs_of_neg (hv.trans hd),abs_of_neg hd,hz,abs_zero]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_ <;> linarith only [hh,hu,hH,hv,hA]

theorem collar (hs : 0<σ) (ht : 0<τ) : ∃ δ>0,∀ P∈box A σ τ,P.first≤δ → Signs P:=by
  have hv : ∀ᶠ u in 𝓝 (0:ℝ),∀ P∈box A σ τ,P.first≤u → Signs P:=by
    apply (compact_box hs ht).eventually_forall_of_forall_eventually
    intro P hp
    rcases hp.2.2.2.2.2.1.eq_or_lt with he|he
    · obtain ⟨ha,hg,hd⟩:=box_spec hs ht hp
      have hv:=signs hp.1 ha hg hd he.symm
      filter_upwards [(continuous_snd.tendsto ((0:ℝ),P)).eventually (open_signs.eventually_mem hv)] with z hz _
      exact hz
    have hc : IsOpen {z : ℝ×Base|z.1<z.2.first}:=isOpen_lt continuous_fst (Base.cont_first.comp continuous_snd)
    filter_upwards [hc.eventually_mem (show ((0:ℝ),P)∈_ from he)] with z hz hx
    exact (hz.not_ge hx).elim
  exact (eventually_mem_nhdsWithin.and (hv.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists

def shell (A σ τ δ ε : ℝ) := box A σ τ ∩ {P | P.first≤δ ∧ ε≤hold Base.first P}
theorem compact_shell (hs : 0<σ) (ht : 0<τ) (δ ε : ℝ) : IsCompact (shell A σ τ δ ε) :=
    (compact_box hs ht).inter_right ((isClosed_le Base.cont_first continuous_const).inter
      (isClosed_le continuous_const (cont_hold Base.cont_first)))

variable {δ ε : ℝ} {f : Coeff}
theorem evacuate (hs : 0<σ) (ht : 0<τ) (he : 0<ε)
    (hsi : ∀ P∈box A σ τ,P.first≤δ → Signs P)
    (hp : P∈shell A σ τ δ ε) (hk : Own f P) (ho : (field f).cycles.encard=1) : Base.negativeAccess f := by
  let T:=shell A σ τ δ ε ∩ closure {Q|Own f Q}
  have hc : IsCompact T:=(compact_shell hs ht δ ε).inter_right isClosed_closure
  obtain ⟨Q,⟨⟨hb,hδ,hε⟩,hq⟩,hmin⟩:=hc.exists_isMinOn ⟨P,hp,subset_closure hk⟩ cn.continuousOn
  obtain ⟨ha,hg,hd⟩:=box_spec hs ht hb
  have hu : chamber Q:=⟨hsi _ hb hδ,ha,hg,hd,pos_hold (he.trans_le hε)⟩
  obtain ⟨R,⟨hN,ha',hf,hs',ht',he'⟩,hr,hw⟩:=hu.improve hb.1 hq ho
  rcases lt_or_ge (N R) 0 with hn|hn
  · exact hr.result hn hw
  have h₁ : 1≤R.a:=by unfold N at hn;linarith only [hn,SecWeak.Gap.bpos hr.gap]
  have hT : erase R∈T :=
    ⟨⟨⟨hn,h₁,ha'.le.trans hb.2.2.1,hb.2.2.2.1.trans hs'.le,hb.2.2.2.2.1.trans ht'.le,hr.2.2.2.2.le,rfl⟩,
      hf.le.trans hδ,hε.trans he'.le⟩,subset_closure (show Own f (erase R) from hw)⟩
  have hv : N Q≤N (erase R) := hmin hT
  exact (hN.not_ge hv).elim
end Chambers.Sct.Glide
