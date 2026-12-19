import HingeRim261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
theorem cycle (hr:Corners.Room f m) (ht:tr f m≠0) (hg:(field f).PeriodicOrbit G):G∈(field f).nest m:=by
  obtain ⟨M,u,g,h,hd,_,ha⟩:=centerFrame hr.low m
  let e:=h.conjugacy
  have hs:=FourCycles.Conjugacy.surrounds_map e.map (hr.surround hg)
  have hz:(field g).eval (e.map m)=0:=(field_eval ..).trans (zero_push h hr.zero)
  have hw:(field g).trace (e.map m)≠0:=(field_trace ..).trans_ne ((h.eigenvalues m).1.trans_ne ht)
  have hc:=e.symm.nest (Ascend.strong_orbit (e.periodic hg) hz ((field_T ..).trans ha) hw hs)
  simpa [FourCycles.Conjugacy.symm,image_image] using hc
structure Guide (f:Coeff) (m:Plane):Prop where
  hs:Safe f m
  good:m∈(field f).good
theorem Guide.room (h:Guide f m):Corners.Room f m:=
  ⟨h.hs.1,(field_eval ..).symm.trans h.good.1,(good_det h.good).trans_eq (field_det ..)⟩
theorem sense (ha:Aligned f m) (hg:m∈(field f).good):0<(jac f m).1.2:=by
  obtain ⟨v,hv,hh⟩:=has_root f
  exact pos_of_mul_pos_left ((Wheel.Wash.focus hg).sign hv) (ha v hv hh).le
theorem Guide.sense (h:Guide f m):0<(jac f m).1.2:=Hinge.sense h.hs.2.2.1 h.good
theorem Guide.direct (h:Guide f m):Direct f m:=fun _ hv=>pos_of_mul_pos_right ((Wheel.Wash.focus h.good).sign hv) h.sense.le
theorem Guide.rim (h:Guide f m) (hg:(field f).PeriodicOrbit G):Rim f m (circle m G):=
  on_rim hg (h.room.surround hg) h.good h.sense
theorem Guide.bound (z:Guide f m):(hits (field f) m).encard≤((field f).nest m).encard:=by
  let F:=field f
  have hg:=z.good
  classical
  have hex (x : ℝ) : ∃ Γ : Orbit, x∈hits F m → Γ∈F.nest m ∧ Γ∩markRay m={launch m x} := by
    by_cases hx : x∈hits F m
    · obtain ⟨Γ,he,hp⟩ := hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
      exact ⟨Γ,fun _=>⟨cycle z.room z.hs.2.1.ne' hp.periodic,he⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose Γ hΓ using hex
  apply Set.encard_le_encard_of_injOn (f := Γ) (fun x hx => (hΓ x hx).1)
  intro x hx y hy he
  have hh := (hΓ x hx).2
  rw [he,(hΓ y hy).2] at hh
  exact launch_injective m (singleton_injective hh.symm)


theorem Guide.limit (z:Guide f m):(hits (field f) m).encard≤2:=z.bound.trans z.hs.ceiling
theorem Guide.near (h:Guide f m):∀ᶠu in 𝓝 (f,m),vel u.1 u.2=0→Guide u.1 u.2:=by
  have hp:=h.good.2
  rw [field_trace,field_det] at hp
  filter_upwards [h.hs.near,(Zeros.tr_continuous.pow 2).continuousAt.eventually_lt
    (continuous_const.mul Zeros.det_continuous).continuousAt hp] with u hs ht he
  exact ⟨hs,(field_eval ..).trans he,by rw [field_trace,field_det];exact ht⟩
theorem Guide.radius (h:Guide f m) (hx:x∈hits (field f) m):
    ∃G,(field f).PeriodicOrbit G ∧ launch m x∈G ∧ Rim f m (circle m G):=by
  obtain ⟨G,he,hp⟩:=hx.1.orbit h.good.1 (sub_eq_zero.mp hx.2)
  exact ⟨G,hp.periodic,(he.symm.subset (mem_singleton _)).1,h.rim hp.periodic⟩
theorem Guide.upto (h:Guide f m) (hx:x∈hits (field f) m):∀y∈Ioc 0 x,HasRay (field f) m y:=by
  obtain ⟨G,_,hg,hh⟩:=h.radius hx
  exact hh.all hx.1.pos ((pegs _).mpr hg)

end Chambers.Hinge
