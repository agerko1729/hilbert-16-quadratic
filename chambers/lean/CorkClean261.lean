import CorkBlock261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Twin.Pair (Absent)
variable {a:Sheet}
theorem backwards (h:Absent f p):Absent (reverse f) (flipY p):=by
  have he:Absent (-f) p:=by
    refine ⟨fun hs=>Safe.rev ?_,fun ht=>h.none (by simpa using ht.rev)⟩
    rw [neg_neg];apply h.safe
    rwa [Node.Focus,trace_jac,determinant_jac,Node.neg_tr,Node.neg_det,neg_sq,←trace_jac,←determinant_jac] at hs
  apply absent_pull (mirror_push (reverse f))
  have hp:act mirror2 (flipY p)+0=p:=by simp [mirror2_apply,flipY_twice]
  rw [hp]
  simpa [reverse,reflect_twice] using he
theorem shifted (h:a.Side) (he:vel (a.F t) p=0) (hd:0<det (a.F t) p):p=0 ∨ p=loc a:=by
  have hv:=h.good.root he
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hv
  have hk:det (a.F t) (point a.w)=det (a.F 0) (point a.w):=by
    apply mul_right_cancel₀ h.split.2.1.ne'
    rw [det_at _ (by simp [poles]) h.split.2.1.ne',det_at _ (by simp [poles]) h.split.2.1.ne']
  rw [←(a.read he).2] at hd ⊢
  rcases hv with hv|hv|hv|hv
  · exact .inl (by simp [point,hv])
  · exact .inr (by rw [hv];rfl)
  · rw [hv] at hd;exact (hd.not_ge (Bow.saddle h t).le).elim
  rw [hv,hk] at hd;exact (hd.not_ge h.determinant.le).elim
theorem far (h:a.Side) (hn:Absent (a.F t) (loc a)) (p:Plane) (hp:p≠0)
    (hz:vel (reverse (a.F t)) p=0) (hf:Node.Focus (jac (reverse (a.F t)) p)):Absent (reverse (a.F t)) p:=by
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  have hd:0<det (reverse (a.F t)) p:=by linarith only [hf,sq_nonneg (tr (reverse (a.F t)) p)]
  rw [←flipY_twice p,Hold.reverse_area] at hd
  rw [←flipY_twice p,Hold.reverse_zero] at hz
  rcases shifted h hz hd with he|he
  · exact (hp (by rw [←flipY_twice p,he,flipY_zero])).elim
  rw [←flipY_twice p,he]
  exact backwards hn
theorem block (h:a.Side) (ht:t^2<4*a.Δ):Lagoon.Block (a.F t):=
  ⟨h.good.rotor ht,h.good.hp _,h.good.simple _,(h.good.range _).sector.infty.1,(h.good.range _).sector.infty.2.2⟩
theorem dusk (h:a.Side) (hs:Bow.safe a) (hp:0<a.sign) (hn:Absent (a.F 0) (loc a)):Hopf.available a.ash:=by
  have he:Lagoon.Block a.ash:=(block h (t:=0) (by linarith only [h.good.pos])).flip
  have hz:Hopf.first a.ash 0<0:=by rw [ash,Lagoon.flip_first];exact neg_neg_of_pos (h.good.repels hp)
  apply Node.Elliptic.clean_available _ hz
  apply he.clean a.ash_mark (far h hn)
  apply Lagoon.Thin.erase _ he a.ash_mark hz
  exact he.sparse (by rw [ash,reverse_twice];exact h.good.range _) (by rw [ash,reverse_twice];exact Bow.shallow h hs) a.ash_level a.ash_mark.ge
theorem water (h:a.Side) (ht:0<tr (a.F 0) (loc a)):Bow.A a+a.u<0:=by
  apply (Bow.damping h).mp
  apply pos_of_mul_pos_right _ (Bow.cp h).le
  rw [←Bow.itr h];exact mul_pos ht (neg_pos.mpr h.un)
theorem shore (h:a.Side) (ht:0<tr (a.F 0) (loc a)) (hv:0≤Bow.A a+a.v) (hn:Absent (a.F 0) (loc a)):a.ashore:=by
  obtain ⟨hp,hs⟩:=Bow.mid h (water h ht) hv
  have he:=dusk h hs hp hn
  have hz:vel a.ash 0=0:=(Hold.reverse_base _).mpr (a.mark 0).1
  obtain ⟨f,hf⟩:=he.exists hz a.ash_mark
  exact ⟨((Hopf.plus_frequent hz a.ash_mark).and_eventually he).mono (fun _ u=>⟨u.1,u.2 u.1⟩),f,Node.Elliptic.related_of hf⟩
end Sheet.Bowing
end Chambers.Sct.Inlet
