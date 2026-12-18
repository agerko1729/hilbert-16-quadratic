import SctStrongCase261

/-! Strict damping bounds are necessary at the
    remaining strong contacts. The exceptional
    ratio of the larger oblique direction does
    not affect this necessity at low index. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
variable {f : Coeff} {u : Plane}

theorem onlyAt.surrounds (h : onlyAt f u) (G : Set Plane) (hg : (field f).PeriodicOrbit G) :
    FourCycles.Surrounds G u:=by
  obtain ⟨m,⟨hm,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hm
  rw [field_det] at hd
  have he : m=u := by by_contra hn;nlinarith only [h.2.2 m hm hn,hd,sq_nonneg ((field f).trace m)]
  rwa [he] at hs

namespace Base
variable {P : Base} {t : ℝ}
theorem Valid.damping (v : P.Valid) (ht : |t|<P.stop 0) :
    (project (P.prepared t)).d=P.model.d:=by
  let c:=project (P.prepared t)
  have h:=v.backFace ht
  have hp:=(v.shears t).comp h.pushes
  have hh:=(hp.eigenvalues 0).1
  simp only [act_zero,zero_add,mark,add_zero,v.offset] at hh
  rw [←field_trace,h.spec] at hh
  have hu : (1+2*c.q)*P.cx+c.d+c.B*P.cy=t*P.cy:=by
    simp [FourCycles.Perko.Chart.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy] at hh
    unfold c cy at *;linarith only [hh]
  have he:=v.centered.linear
  change (1+2*P.model.q)*P.cx+P.model.d+P.model.B*P.cy=0 at he
  change c.d=P.model.d
  have hv:=v.coefs t ht
  rw [show c.q=P.index from hv.1,show c.B=P.mixedBack+t from hv.2.1] at hu
  rw [v.spec.1,v.spec.2.1] at he
  linarith only [he,hu]
end Base

theorem damping_pos {c : RChart} (h : Range c) (he : c.B=0) (hy : 0<u.2) (hg : c.HasOrbit u) : 0<c.d:=by
  obtain ⟨G,⟨z,hz,hz',⟨T,hT,hper⟩,e⟩,hs⟩ := hg
  let L : FourCycles.Loop c.field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range L.z) u from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hy.trans hs)).elim
  obtain ⟨t,ht⟩:=FourCycles.Perko.Chart.damping_zero L
  simp only [FourCycles.Perko.Chart.damping,he,zero_mul,add_zero,sub_eq_zero] at ht
  rw [ht]
  exact div_pos (mul_pos (by linarith only [h.pos]) h.base) (hl t)
end Chambers.Sct

namespace Chambers.Sct.Menace.Touch
open Chambers.Affine
variable {f : Coeff} (k : Touch f)
def Q:=k.P.op
def F:=k.P.F 0 k.t
def c:=project (k.Q.prepared (-k.t))
def m:=Chart.offset (k.Q.prepared (-k.t))
def M:=compose (Chart.shear (k.Q.prepared (-k.t))) k.Q.A
theorem v : k.Q.Valid:=k.valid.op.valid (neg_pos.mpr k.neg)
theorem e : |-k.t|<k.Q.stop 0:=by rw [Q,Base.op_stop,abs_neg,abs_of_pos k.time.1];exact k.time.2
theorem face : Face (k.Q.prepared (-k.t)):=k.v.backFace k.e
theorem range : Range k.c:=k.face.positive
theorem mark : 0<k.m.2:=k.face.height
theorem index : k.c.q<1/3:=by
  have h:=(k.v.coefs _ k.e).1
  rw [Q,Base.index,Base.op_k,Base.op_w] at h
  exact h.trans_lt k.low
theorem mat_pos : 0<determinant k.M:=by
  rw [M,det_comp];exact mul_pos (Chart.shear_direct k.face.mixed) k.Q.detA
theorem push : Pushes k.M k.m (reverse k.F) (raw k.c).make:=by
  have hp:=(k.v.shears (-k.t)).comp k.face.pushes
  rw [act_zero,zero_add,show k.Q.F 0 (-k.t)=reverse k.F from k.P.op_shear _] at hp
  rw [←Perturb.coefficients_field (Chart.process _),k.face.spec,←coeff] at hp
  exact hp
theorem sink : loneSink (raw k.c).make k.m:=by
  have ht : 0<tr k.F 0:=by rw [F,Base.mark];have:=k.time.1;positivity
  have hs : loneSink (reverse k.F) 0:=⟨sole_reverse (stage k.valid k.neg ⟨k.time.1.le,k.time.2⟩).sole,
    by rw [reverse_tr];exact neg_neg_of_pos ht⟩
  simpa only [act_zero,zero_add] using hs.push k.push
theorem unit : neutral (raw k.c).make:=by
  apply k.push.orbital.carry_neutral
  apply (reflect_frame _).carry_neutral
  simpa only [neg_one_smul,F] using Chambers.reverse_neutral k.failure

theorem positive (ho : (field f).cycles.encard=1) : Base.negativeAccess f ∨ 0<k.c.B:=by
  rcases lt_trichotomy k.c.B 0 with hb|hb|hb
  · have he : k.c.field.eval k.m=0:=by rw [←spec,field_eval];exact k.sink.1.1
    have ht : k.c.field.trace k.m<0:=by rw [←spec,field_trace];exact k.sink.2
    have h:=(k.range.expels (.inl hb) he k.mark ht).clean
    rw [←spec] at h
    exact (h.no_neutral k.sink.1.surrounds k.unit).elim
  swap;exact .inr hb
  left
  obtain ⟨z,t,hz,_⟩:=k.unit
  have hh:=hz.projects
  have hs:=k.sink.1.surrounds _ hh
  rw [spec] at hh
  have ht:=damping_pos k.range hb k.mark ⟨_,hh,hs⟩
  have hd : 0<k.Q.model.d:=ht.trans_eq (k.v.damping k.e)
  obtain ⟨u,hu,_,_,hj⟩:=((show ∀ᶠ u in 𝓝[>] k.t,u∈Ioo k.t (k.P.stop 0) from Ioo_mem_nhdsGT k.time.2).and k.incoming).exists
  apply k.valid.absorb k.neg _ ho
  apply k.valid.contract k.neg ⟨k.time.1.trans hu.1,hu.2⟩ _ hj ho
  intro s hs
  have hv : |-s|<k.Q.stop 0:=by rw [Q,Base.op_stop,abs_neg,abs_of_nonneg hs.1];exact hs.2.trans_lt hu.2
  exact (k.v.backFace hv).damping (hd.trans_eq (k.v.damping hv).symm)
end Chambers.Sct.Menace.Touch
