import SctBackShift261

/-! Coverage of the invariant-line case and exact
    separation of the remaining signed one-saddle rows. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole)
open Perturb (coefficients)
variable {f : Coeff} {c : RChart} {u : Plane} {A : Matrix2}

def bump (c : RChart) (u : Plane) (t : ℝ) : RChart :=
  ⟨c.q,c.B,c.C,c.d,c.e,c.j+t*(c.d+c.B*u.2)-c.q*t^2,t*u.2⟩
def bumped (c : RChart) (u : Plane) (t : ℝ) := frame (bump c u t) (-t,u.2)

theorem bump_zero (h : c.g=0) (he : c.field.eval u=0) (hy : 0<u.2) : u.1=0 := by
  have he:=congrArg Prod.snd he
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,h] at he
  exact he.resolve_right hy.ne'

theorem bump_eq (h : c.g=0) (he : c.field.eval u=0) (hy : 0<u.2) (t : ℝ) :
    (bump c u t).field.eval (-t,u.2)=0 := by
  have hx:=bump_zero h he hy
  have he:=congrArg Prod.fst he
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,hx] at he
  ext <;> simp [bump,FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval]
  linear_combination he

theorem bump_start (h : c.g=0) (he : c.field.eval u=0) (hy : 0<u.2) : bumped c u 0=frame c u := by
  unfold bumped frame
  simp [bump,bump_zero h he hy]

theorem bump_cont (c : RChart) (u : Plane) : Continuous (bumped c u) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [bumped,frame,bump] <;> fun_prop

theorem line_single (hp : Pushes A u f (coefficients c.field))
    (hd : 0<determinant A) (hy : 0<u.2) (hb : c.g=0) (hq : 0<c.q) (hk : c.q<1) (hc : 0<c.C)
    (hf : f∈U) (hs : Node.Source f 0) (hl : leadingTag f=0) (ho : sizes f 0=(1,1)) :
    Base.accessible f := by
  have hz := (center hp hs.1).1
  let g := frame c u
  have hh := reframe hp hs.1
  have he : JoinedIn U f g := hh.joined hd hf
  have hv : Sole g := sole_push ⟨hs.1,hs.2.1,hs.2.2.2⟩ hh
  have ht : 0<tr g 0 := by simpa only [act_zero,add_zero] using hs.2.2.1.trans_eq (hh.eigenvalues 0).1.symm
  have hsize : sizes g 0=(1,1) := by simpa [act_zero] using (hh.sizes_eq 0).symm.trans ho
  have hi : ¬badInfinity f := fun e => (regular_iff _).mp hf (.inr (.inl e))
  have hlg := leading_of_good_infinity (show ¬badInfinity g from fun e=>hi (hh.inverse.infinity e))
  have htag := ((Node.Elliptic.direct_tags hh hi hd).1.symm.trans hl)
  have htr : Continuous (fun f => tr f 0) := by unfold tr;fun_prop
  have hw : Tendsto (bumped c u) (𝓝[>] (0:ℝ)) (𝓝 g) := by
    simpa only [bump_start hb hz hy] using ((bump_cont c u).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨s,hs,ha,hv,ht,hh'⟩ := (eventually_mem_nhdsWithin.and (hw.eventually
    ((keep_size he.target_mem hv.1).and ((hv.near hlg).and
      ((htr.continuousAt.eventually_const_lt ht).and (Zeros.leading_persists hlg)))))).exists
  have hp : Positive (bumped c u s) := ⟨Id2,(-s,u.2),bump c u s,id_pos,frame_push (bump_eq hb hz hy s),
    ⟨hq,hk,hc,mul_pos hs hy⟩,hy⟩
  have hv' : vel (bumped c u s) 0=0 := by simp [bumped,frame,vel,hom]
  have ha := ha hv'
  have hv := hv hv'
  obtain ⟨P,hP,hh⟩ := hp.single ha.1.target_mem ⟨hv.1,hv.2.1,ht,hv.2.2⟩ (hh'.2.trans htag) (ha.2.trans hsize)
  exact ⟨P,hP,hh.prepend (he.trans ha.1)⟩

theorem possible_single (hf : f∈U) (hs : Node.Source f 0) (hr : Wheel.Rotor f)
    (ha : angularTag f=3) (hl : leadingTag f=0) (ho : sizes f 0=(1,1)) :
    Base.accessible f ∨ ∃ P : Base,P.backCarry f := by
  obtain ⟨A,u,c,hd,hp,hq,hk,hc,hy⟩ := middle hf hr ha hl
  rcases lt_trichotomy 0 c.g with he|he|he
  · exact .inl ((show Positive f from ⟨A,u,c,hd,hp,⟨hq,hk,hc,he⟩,hy⟩).single hf hs hl ho)
  · exact .inl (line_single hp hd hy he.symm hq hk hc hf hs hl ho)
  exact .inr (backward (switch hd hp hq hk hc he hy) hf hs (occupied_iff.mpr (by rw [ho];exact one_ne_zero)))

def Base.backLow (f : Coeff) := ∃ P : Base,P.backCarry f ∧ P.index<1/3 ∧
  (¬P.op.openBack ∨ (0≤P.first ∧ 3*P.b+6≤P.a ∧ ¬P.op.affordable))
def Base.frontHigh (f : Coeff) := ∃ P : Base,P.Pure ∧ P.Chosen f ∧ 0≤P.d ∧ ¬P.tail 0

theorem singles_remainder {x : Row} (hx : x∈singles) :
    Base.negativeAccess (reflect x) ∨ Base.frontHigh (reflect x) ∨ Base.backLow (reflect x) := by
  obtain ⟨hf,hs,hr,ha,hl,he⟩ := row_spec x hx.1
  have ho := he.trans hx.2
  have ho' := congrArg Prod.fst ho
  rcases possible_single hf hs hr ha hl ho with ⟨P,h,hc⟩|⟨P,h⟩
  · rcases lt_or_ge P.d 0 with hd|hd
    · exact .inl ⟨P,h.1,hd,hc⟩
    by_cases ht : P.tail 0
    · exact .inl (h.calm.lower_access h.1.pos ht hc)
    exact .inr (.inl ⟨P,h,hc,hd,ht⟩)
  rcases le_or_gt (1/3) P.index with he|he
  · exact .inl (h.above he ho')
  by_cases hh : P.op.openBack
  swap;exact .inr (.inr ⟨P,h,he,.inl hh⟩)
  rcases lt_or_ge P.first 0 with hk|hk
  · exact .inl (h.standard hh ho' (.inl hk))
  rcases lt_or_ge P.a (3*P.b+6) with ha|ha
  · exact .inl (h.light hh ho' ha)
  by_cases hi : P.op.affordable
  swap;exact .inr (.inr ⟨P,h,he,.inr ⟨hk,ha,hi⟩⟩)
  obtain ⟨v,hz,t,ht,hj,_⟩ := h
  have hr:=v.op.valid (neg_pos.mpr hz)
  have hn:=v.contract hz ht (fun s hs => hr.shallow hh (neg_nonpos.mpr hs.1)) hj ho'
  left;apply hi.clears hr (neg_nonneg.mpr (v.peg_sign hz hn.2.trap)) ha
  rwa [Base.op_op]

end Chambers.Sct
