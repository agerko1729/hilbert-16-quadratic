import PorticoLift261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V:Plane→Plane} {d:Coeff} {R:ℝ} {k:Key}
lemma center (h:Rotor f):∀ᶠx:Coeff×Plane in 𝓝 (f,0),vel x.1 0=0→x.2≠0→0<Wheel.spin x.1 x.2:=by
  have hc:Continuous (fun x:(Coeff×Plane)×Plane=>Wheel.initial x.1.1 x.2+‖x.1.2‖*ang x.1.1 x.2):=by
    unfold Wheel.initial wedge act jac ang hom;fun_prop
  have ht:∀ᶠx:Coeff×Plane in 𝓝 (f,0),∀w∈ball,0<Wheel.initial x.1 w+‖x.2‖*ang x.1 w:=by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    exact fun w hw=>(hc.tendsto ((f,0),w)).eventually_const_lt (by simpa using h.rot w (nn hw))
  filter_upwards [ht] with x ht he hn
  have he₁:=congrArg Prod.fst he
  have he₂:=congrArg Prod.snd he
  simp [vel,hom] at he₁ he₂
  have ha (v:Plane) (r:ℝ):Wheel.spin x.1 (r • v)=r^2*(Wheel.initial x.1 v+r*ang x.1 v):=by
    simp [Wheel.spin,Wheel.initial,wedge,act,jac,ang,vel,hom,he₁,he₂];ring
  rw [←recovered hn,ha]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)) (ht _ (on_sphere hn))
namespace Lift
variable (h:Lift f d K V) (e:Guard f K)
include h e
theorem interior_spin (p:Plane):∀ᶠx:Key×Plane in 𝓝 ((0,d),p),
    0<x.1.1→vel (path f x.1) 0=0→x.2≠0→warp V x.1.1 x.2∈closure (inner K)→0<Wheel.spin (path f x.1) x.2:=by
  by_cases hn:p=0
  · subst p
    have hc:Continuous (fun x:Key×Plane=>(path f x.1,x.2)):=by unfold path;fun_prop
    have ht:=center e.toRotor
    rw [←start (f:=f) (d:=d)] at ht
    exact ((hc.tendsto ((0,d),0)).eventually ht).mono fun _ h _ ha hb _=>h ha hb
  by_cases hm:p∈closure (inner K)
  swap
  · rw [←stand (V:=V) (p:=p)] at hm
    exact ((h.cp.tendsto ((0,d),p)).eventually (isClosed_closure.isOpen_compl.mem_nhds hm)).mono fun _ h _ _ _ hk=>(h hk).elim
  rcases (e.closed_spin hm).eq_or_lt with hs|hs
  · have hw: p∈rim K:=(e.closure_cases hm).resolve_left fun hp=>(e.positive hp hn).ne hs
    have hh:= (e.moving hw).resolve_left (not_lt_of_ge hs.ge)
    filter_upwards [(h.cb.tendsto ((0,d),p)).eventually_lt_const (h.at_knot hw hh)] with x hx hp _ _ hs
    rw [before_eq];exact sub_pos.mpr ((mul_neg_of_pos_of_neg hp hx).trans_le (e.closed_spin hs))
  have hc:Continuous (fun x:Key×Plane=>Wheel.spin (path f x.1) x.2):=by unfold Wheel.spin path vel hom wedge;fun_prop
  rw [←start (f:=f) (d:=d)] at hs
  exact ((hc.tendsto ((0,d),p)).eventually_const_lt hs).mono fun _ h _ _ _ _=>h
theorem cone_wedge (p:Plane):∀ᶠx:Key×Plane in 𝓝 ((0,d),p),∀w,(warp V x.1.1 x.2,w)∈Portico.cone f K→0<wedge (guide f V x.1 x.2) w:=by
  have hm:∀ᶠx:Key×Plane in 𝓝 ((0,d),p),∀z∈Portico.cone f K,
      warp V x.1.1 x.2=z.1→0<wedge (guide f V x.1 x.2) z.2:=by
    apply (compact_cone e).eventually_forall_of_forall_eventually
    rintro ⟨u,v⟩ hu
    by_cases hn:p=u
    · subst u
      have hs:Continuous (fun x:(Key×Plane)×(Plane×Plane)=>guide f V x.1.1 x.1.2):=h.cg.comp continuous_fst
      have hc:Continuous (fun x:(Key×Plane)×(Plane×Plane)=>wedge (guide f V x.1.1 x.1.2) x.2.2):= (hs.fst.mul continuous_snd.snd.snd).sub (hs.snd.mul continuous_snd.snd.fst)
      exact ((hc.tendsto (((0,d),p),p,v)).eventually_const_lt (by simpa using h.cone p v hu)).mono fun _ h _=>h
    have ht:∀ᶠx:(Key×Plane)×(Plane×Plane) in 𝓝 (((0,d),p),u,v),warp V x.1.1.1 x.1.2≠x.2.1:=
      (isOpen_ne_fun (h.cp.comp continuous_fst) continuous_snd.fst).mem_nhds (by simpa using hn)
    exact ht.mono fun _ h he=>(h he).elim
  exact hm.mono fun _ h _ ht=>h _ ht rfl
end Lift
end Chambers.Portico
