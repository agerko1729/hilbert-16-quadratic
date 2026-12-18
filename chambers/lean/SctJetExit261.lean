import SctCutJet261

/-! Infinitesimal outward comparisons, including
    displacement of the old saddle past a corner
    in the later radial graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}

def FieldGap (P : Base) := SecWeak.Gap P.a P.b (-P.h)

def checked (P E : Base) (V : Plane→Plane) (x : Plane) :=
    ContDiffAt ℝ 1 V x ∧ complete P x (reaction P V (stage E) x)
def testMap (P : Base) (V : Plane→Plane) (q : Pulse) (x : Plane) :=
    DifferentiableAt ℝ V x ∧ complete P (liftMap V q.1.2 x) (reaction P V q x)

theorem continuous_new : Continuous (fun z : Pulse×Plane=>vel (fnew P z.1) z.2) := by
  simp only [fnew_eq];have:=Base.contW
  unfold changeAt vel hom;fun_prop

theorem continuous_reaction {q : Pulse} (hd : ContDiffAt ℝ 1 V x) :
    ContinuousAt (fun z : Pulse×Plane=>reaction P V z.1 z.2) (q,x) := by
  have hv : ContinuousAt (fun z : Pulse×Plane=>V z.2) (q,x) :=
    hd.continuousAt.comp (f:=Prod.snd) (x:=(q,x)) continuousAt_snd
  have h₁ : ContinuousAt (fun z : Pulse×Plane=>fderiv ℝ V z.2) (q,x) :=
    (hd.continuousAt_fderiv one_ne_zero).comp (f:=Prod.snd) (x:=(q,x)) continuousAt_snd
  have h₂:=continuous_new (P:=P)
  have h₃:=Base.contW
  unfold reaction
  refine ContinuousAt.add ?_ (h₁.clm_apply h₂.continuousAt)
  unfold changeAt Lyap.homD vel hom;fun_prop

theorem cont_lift (h : Cover V S) : Continuous (fun z : Pulse×Plane=>liftMap V z.1.1.2 z.2) := by
  have :=h.cont
  unfold liftMap;fun_prop

theorem checked.near (h : checked P E V x) (hv : Cover V S) :
    ∀ᶠ z : Pulse×Plane in 𝓝 (stage E,x),testMap P V z.1 z.2 := by
  have hc : ContinuousAt (fun z : Pulse×Plane=>(P,liftMap V z.1.1.2 z.2,reaction P V z.1 z.2)) (stage E,x) :=
    continuousAt_const.prodMk ((cont_lift hv).continuousAt.prodMk (continuous_reaction h.1))
  have he : complete P (liftMap V (stage E).1.2 x) (reaction P V (stage E) x) := by
    rw [show (stage E).1.2=0 from rfl,liftMap,zero_smul,add_zero];exact h.2
  filter_upwards [hc.tendsto.eventually (open_complete.eventually_mem he),
    (continuous_snd.tendsto (stage E,x)).eventually (h.1.eventually (by simp))] with z hz hd
  exact ⟨hd.differentiableAt one_ne_zero,hz⟩

theorem Cover.moves (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → (h.step q.1.2).exits (fnew P q) P.W K := by
  have hh : ∀ᶠ q in 𝓝 (stage E),∀ x∈rim K∪S,liftMap V q.1.2 x∈rim K → testMap P V q x := by
    apply (hg.compact_rim.union h.compact).eventually_forall_of_forall_eventually
    intro x _
    by_cases he : x∈rim K
    · exact ((hE _ he).near h).mono fun _ hx _=>hx
    have hk : liftMap V (stage E).1.2 x∈(rim K)ᶜ:= by simpa [stage,liftMap] using he
    filter_upwards [((cont_lift h).tendsto (stage E,x)).eventually (hg.compact_rim.isClosed.isOpen_compl.eventually_mem hk)] with z hz hp
    exact (hz hp).elim
  filter_upwards [hh] with q hq ht x hx
  change liftMap V q.1.2 x∈rim K at hx
  obtain ⟨hd,hm⟩:=hq _ (h.reach hx) hx
  obtain ⟨hc,he⟩:=move_rate (P:=P) (q:=q) hd
  let p:=liftMap V q.1.2 x
  let u:=reaction P V q x
  refine ⟨hc,?_⟩
  change 0<wedge (fderiv ℝ (liftMap V q.1.2) x (vel (fnew P q) x)) (vel P.W p) ∨
    0<(fderiv ℝ (liftMap V q.1.2) x (vel (fnew P q) x)).1 ∧ ∀ r∈closure (inner K),r.1≤p.1
  rw [he]
  rcases hm.pass (coned hL hg (Guard.rim_closure hx)) with hp|⟨hp,hk⟩
  · left
    change 0<wedge (vel P.W p+q.1.2 • u) (vel P.W p)
    rw [show wedge (vel P.W p+q.1.2 • u) (vel P.W p)=q.1.2*wedge u (vel P.W p) by simp [wedge];ring]
    exact mul_pos ht hp
  right
  change p=(1,0) at hk
  change 0<(vel P.W p+q.1.2 • u).1 ∧ _
  rw [hk,show vel P.W (1,0)=0 from (SecWeak.other ..).1,zero_add]
  refine ⟨mul_pos ht hp,fun z hz=>?_⟩
  obtain ⟨_,_,hl,hu,_⟩:=colors hL.1
  simpa using (coned hL hg hz).weak hl hu
end Chambers.Sct.Cut