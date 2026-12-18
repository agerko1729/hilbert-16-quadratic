import HoldTilt261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
open Strand.March (go)
variable {f:Coeff} {P:Base} {r:ℝ} {p:Plane}
def evolve (t:ℝ) (z:Base×Plane):=(z.1,travel t z)
theorem follow (hp:p∈sky P) (t:ℝ) : go P.W p t∈sky P:=by
  have hc:Continuous (evolve t):=continuous_fst.prodMk (continuous_travel t)
  have hh: loops ⊆ (evolve t) ⁻¹' closure loops:=by
    rintro z ⟨hs,K,hg,hk⟩
    apply subset_closure
    change Sectorial z.1 ∧ ∃K,Guard z.1.W K ∧ go z.1.W z.2 t∈rim K
    exact ⟨hs,K,hg,march_rim hg hk t⟩
  have hm:=closure_minimal hh (isClosed_closure.preimage hc) (show (P,p)∈closure loops from hp)
  simpa only [mem_preimage,evolve,travel,sky] using hm
def leftRay : Set Plane:={z|z.1≤0 ∧ z.2=0}
theorem state.left (h:state f P):∃x∈leftRay,(P,x)∈loops:=by
  obtain ⟨r,hr⟩:=h.1
  have ht:∃K,Guard P.W K:=by
    by_contra! hh
    exact h.2.1 ⟨hr.clean hh,hr.merit⟩
  obtain ⟨K,hK⟩:=ht
  obtain ⟨s,hs,hp⟩:=hK.point (p:=(-1,0)) (by simp)
  exact ⟨s • (-1,0),by simpa [leftRay] using hs.le,hr.localRim,K,hK,hp⟩
theorem Stop.left (h:Stop f P r):∃p∈leftRay,p∈sky P:=by
  by_contra! he
  obtain ⟨B,hB,hb⟩:=confines h.high
  have hc:IsClosed leftRay:=(isClosed_le continuous_fst continuous_const).inter (isClosed_eq continuous_snd continuous_const)
  have ht:∀ᶠ Q in 𝓝 P,∀x∈B∩leftRay,(Q,x)∉closure loops:=by
    apply (hB.inter_right hc).eventually_forall_of_forall_eventually
    intro x hx
    exact isClosed_closure.isOpen_compl.eventually_mem (he x hx.2)
  have hv:∃ᶠ Q in 𝓝 P,state f Q:=mem_closure_iff_frequently.mp h.edge.lower
  obtain ⟨Q,hq,hb,ht⟩:=(hv.and_eventually (hb.and ht)).exists
  obtain ⟨p,hp,hh⟩:=hq.left
  obtain ⟨_,K,hK,hr⟩:=show (Q,p)∈loops from hh
  exact ht _ ⟨hb K hK (Guard.rim_closure hr),hp⟩ (subset_closure hh)
end Chambers.Sct.Hold
namespace Chambers.Sct.Rich.Axis.Move
variable {q:Point} {u:ℝ→Plane} {s:ℝ→ℝ}
theorem sometimes (h:Move q u s) {I:Set ℝ} (ho:IsOpen I) (hi:I.Nonempty) :
    ∃t∈I,(u t).1≠0 ∧ (u t).2≠1 := by
  by_contra! hn
  have hz:∀t∈I,(u t).1=0:=by
    intro t ht;by_contra he
    have hh:(fun v=>(u v).2)=ᶠ[𝓝 t](fun _=>1):=
      ((ho.eventually_mem ht).and (h.du.fst.continuousAt.eventually_ne he)).mono fun v hv=>hn v hv.1 hv.2
    have ha:=(h.dy t).unique ((hasDerivAt_const t 1).congr_of_eventuallyEq hh)
    rw [hn t ht he,mul_one] at ha
    exact mul_ne_zero (h.pos t).ne' he ha
  obtain ⟨t,ht⟩:=hi
  have hx:HasDerivAt (fun v=>(u v).1) (s t*(vel q.f (u t)).1) t:=(h.rate t).fst
  have hh:(fun v=>(u v).1)=ᶠ[𝓝 t](fun _=>0):=(ho.eventually_mem ht).mono hz
  have hv:=(mul_eq_zero.mp (hx.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hh))).resolve_left (h.pos t).ne'
  exact h.real t (Prod.ext hv (by simp [q.rate,hz t ht]))
theorem goes (h:Move q u s) (hr:0<(u 0).2):StrictMono (q.energy ∘ u) := by
  have hu(x:ℝ):0<(u x).2:=pos_of_mul_pos_right (h.agree hr.ne' x) hr.le
  have hd(v:ℝ):HasDerivAt (q.energy ∘ u) (s v*q.rise (u v)) v:=q.change (h.rate v) (hu v)
  have hm:Monotone (q.energy ∘ u):=monotone_of_deriv_nonneg (fun v=>(hd v).differentiableAt)
    (fun v=>(hd v).deriv.symm ▸ mul_nonneg (h.pos v).le (q.weak (hu v)))
  intro a b hab
  refine lt_of_le_of_ne (hm hab.le) (fun e=>?_)
  obtain ⟨j,hj,hy,he⟩:=h.sometimes isOpen_Ioo (nonempty_Ioo.mpr hab)
  have hh:(q.energy ∘ u)=ᶠ[𝓝 j](fun _=>(q.energy ∘ u) a):=by
    filter_upwards [isOpen_Ioo.eventually_mem hj] with t ht
    exact le_antisymm ((hm ht.2.le).trans_eq e.symm) (hm ht.1.le)
  exact (mul_pos (h.pos j) (q.strict (hu j) hy he)).ne' ((hd j).unique
    ((hasDerivAt_const j _).congr_of_eventuallyEq hh))
end Chambers.Sct.Rich.Axis.Move