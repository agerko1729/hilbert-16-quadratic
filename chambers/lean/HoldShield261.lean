import HoldReverse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E:Base} {K S:Set Plane} {V:Plane→Plane} {f:Coeff} {L:Deform} {t:ℝ}

def changeRim (P:Base) (L:Deform) (f:Coeff) (t:ℝ) (p:Plane):=
  t⁻¹ • (fderiv ℝ L.R p (vel f p)-vel P.W (L.R p))
def Armored (P:Base) (L:Deform) (f:Coeff) (t:ℝ) (K:Set Plane):=
  ∀p,L.R p∈rim K → ContDiffAt ℝ 1 L.R p ∧ complete P (L.R p) (changeRim P L f t p)

theorem Armored.near (h:Armored P L f t K) (hg:Guard P.W K) : ∀ᶠ k in 𝓝 f, Armored P L k t K:=by
  have hh : ∀ᶠ k in 𝓝 f,∀x∈L.R ⁻¹' rim K,complete P (L.R x) (changeRim P L k t x):=by
    apply (L.proper _ hg.compact_rim).eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨hd,hc⟩:=h x hx
    have hv:Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
    have hy:Continuous (fun z:Coeff×Plane=>vel P.W (L.R z.2)):=by have:=L.contR;unfold vel hom;fun_prop
    have hj:ContinuousAt (fun z:Coeff×Plane=>fderiv ℝ L.R z.2) (f,x):=
      (hd.continuousAt_fderiv one_ne_zero).comp (f:=Prod.snd) (x:=(f,x)) continuousAt_snd
    have hk:ContinuousAt (fun z:Coeff×Plane=>(P,L.R z.2,changeRim P L z.1 t z.2)) (f,x):=
      continuousAt_const.prodMk ((L.contR.comp continuous_snd).continuousAt.prodMk
        ((continuousAt_const (y:=t⁻¹)).smul ((hj.clm_apply hv.continuousAt).sub hy.continuousAt)))
    exact hk.tendsto.eventually (open_complete.eventually_mem hc)
  filter_upwards [hh] with k hh x hx;exact ⟨(h x hx).1,hh x hx⟩

theorem Armored.exits (h:Armored P L f t K) (hg:Guard P.W K) (hL:Sectorial P) (ht:0<t) :
    L.exits f P.W K:=by
  intro x hx
  obtain ⟨hd,hm⟩:=h _ hx
  let p:=L.R x
  let u:=changeRim P L f t x
  have he : fderiv ℝ L.R x (vel f x)=vel P.W p+t • u := by
    simp only [p,u,changeRim,smul_smul,mul_inv_cancel₀ ht.ne',one_smul];abel
  refine ⟨hd.differentiableAt one_ne_zero,?_⟩
  rw [he]
  rcases hm.pass (hL.cone hg (Guard.rim_closure hx)) with hp|⟨hp,hk⟩
  · left
    change 0<wedge (vel P.W p+t • u) (vel P.W p)
    rw [show wedge (vel P.W p+t • u) (vel P.W p)=t*wedge u (vel P.W p) by simp [wedge];ring]
    exact mul_pos ht hp
  right
  change p=(1,0) at hk
  change 0<(vel P.W p+t • u).1 ∧ _
  rw [hk,show vel P.W (1,0)=0 from (SecWeak.other ..).1,zero_add]
  refine ⟨mul_pos ht hp,fun z hz=>?_⟩
  obtain ⟨_,_,hl,hu,_⟩:=colors hL.1
  change z.1≤p.1; rw [hk]
  simpa using (hL.cone hg hz).weak hl hu

def heavy (P:Base) (V:Plane→Plane) (q:Pulse) (x:Plane) :=
  ContDiffAt ℝ 1 V x ∧ complete P (liftMap V q.1.2 x) (reaction P V q x)
theorem checked.heavy {x:Plane} (h:checked P E V x) (hv:Cover V S) : ∀ᶠ z:Pulse×Plane in 𝓝 (stage E,x),
    Cut.heavy P V z.1 z.2 := by
  filter_upwards [h.near hv,(continuous_snd.tendsto (stage E,x)).eventually (h.1.eventually (by simp))] with z hz hd
  exact ⟨hd,hz.2⟩
theorem heavy.armor {q:Pulse} {x:Plane} (hh:heavy P V q x) (h:Cover V S) (ht:0<q.1.2):
    ContDiffAt ℝ 1 (h.step q.1.2).R x ∧
      complete P (liftMap V q.1.2 x) (changeRim P (h.step q.1.2) (fnew P q) q.1.2 x) := by
  have hd:=hh.1
  obtain ⟨_,he⟩:=move_rate (P:=P) (q:=q) (hd.differentiableAt one_ne_zero)
  have hu:changeRim P (h.step q.1.2) (fnew P q) q.1.2 x=reaction P V q x:=by
    unfold changeRim
    change q.1.2⁻¹ • (fderiv ℝ (liftMap V q.1.2) x (vel (fnew P q) x)-vel P.W (liftMap V q.1.2 x))=_
    rw [he,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  rw [hu]
  exact ⟨contDiffAt_id.add (hd.const_smul q.1.2),hh.2⟩
theorem Cover.armored (h : Cover V S) (hg : Guard P.W K) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → Armored P (h.step q.1.2) (fnew P q) q.1.2 K := by
  have hh : ∀ᶠ q in 𝓝 (stage E),∀ x∈rim K∪S,liftMap V q.1.2 x∈rim K → heavy P V q x := by
    apply (hg.compact_rim.union h.compact).eventually_forall_of_forall_eventually
    intro x _
    by_cases he : x∈rim K
    · exact ((hE _ he).heavy h).mono fun _ hx _=>hx
    have hk : liftMap V (stage E).1.2 x∈(rim K)ᶜ:= by simpa [stage,liftMap] using he
    filter_upwards [((cont_lift h).tendsto (stage E,x)).eventually (hg.compact_rim.isClosed.isOpen_compl.eventually_mem hk)] with z hz hp
    exact (hz hp).elim
  filter_upwards [hh] with q hq ht x hx
  change liftMap V q.1.2 x∈rim K at hx
  exact (hq _ (h.reach hx) hx).armor h ht
end Chambers.Sct.Cut