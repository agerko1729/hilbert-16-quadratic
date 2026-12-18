import SctJetAlong261
import SctResPass261

/-! Independent opening of the two collisions.
    The last slope is a test point strictly above
    the middle root of the perturbed angular cubic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable (P : Base)

def height (a b h z : ℝ) := (z^3+(1+b-a)*z+h)/(1+z^2)
def width (a h : ℝ) := h^2/(4*a)
def key : Base := (((P.a,P.b-width P.a P.h),(P.h,P.d-height P.a P.b P.h P.z)),P.z)
def lock : Base :=
  let b:=P.b+width P.a P.h
  (((P.a,b),(P.h,P.d+height P.a b P.h P.z)),P.z)
def opened := 0<(key P).b ∧ 0<(key P).d
def full := 0<P.a ∧ 0<P.z ∧ P.d<P.h ∧ P.first<0
def seam := (key P).b=0 ∧ (key P).d=0
def adheres (f : Coeff) :=
    P∈closure {Q : Base | opened Q ∧ (cutLift Q).Pure ∧ (cutLift Q).Chosen f}

theorem lock_key : lock (key P)=P := by simp [lock,key,Base.a,Base.b,Base.h,Base.d,Base.z]
theorem key_lock : key (lock P)=P := by simp [lock,key,Base.a,Base.b,Base.h,Base.d,Base.z]
theorem continuous_key (ha : P.a≠0) : ContDiffAt ℝ 1 key P := by
  unfold key height width Base.a Base.b Base.h Base.d Base.z at *
  fun_prop (disch:=positivity)
theorem continuous_lock (ha : P.a≠0) : ContDiffAt ℝ 1 lock P := by
  unfold lock height width Base.a Base.b Base.h Base.d Base.z at *
  fun_prop (disch:=positivity)
theorem key_d : (1+P.z^2)*(key P).d= -P.cubic P.z := by
  change (1+P.z^2)*(P.d-height P.a P.b P.h P.z)=_
  unfold height Base.cubic;field_simp;ring
theorem key_b (ha : P.a≠0) : 4*P.a*(key P).b=4*P.a*P.b-P.h^2 := by
  change 4*P.a*(P.b-width P.a P.h)=_
  unfold width;field_simp

variable {P} {f : Coeff}

theorem open_full : IsOpen {P | full P} := by
  have ha : Continuous Base.a:=by unfold Base.a;fun_prop
  have hz : Continuous Base.z:=by unfold Base.z;fun_prop
  have hd : Continuous Base.d:=by unfold Base.d;fun_prop
  have hh : Continuous Base.h:=by unfold Base.h;fun_prop
  exact (isOpen_lt continuous_const ha).inter ((isOpen_lt continuous_const hz).inter
    ((isOpen_lt hd hh).inter (isOpen_lt Base.cont_first continuous_const)))

theorem opened_iff (ha : 0<P.a) : opened P ↔ FieldGap P ∧ P.cubic P.z<0 := by
  have he:=key_b P ha.ne'
  have hf:=key_d P
  constructor
  · rintro ⟨hb,hd⟩
    exact ⟨⟨ha,by linarith only [he,mul_pos ha hb]⟩,
      by linarith only [hf,mul_pos (show 0<1+P.z^2 by positivity) hd]⟩
  rintro ⟨hg,hd⟩
  exact ⟨pos_of_mul_pos_right (he.symm ▸ (by linarith only [hg.2] : 0<4*P.a*P.b-P.h^2)) (by positivity),
    pos_of_mul_pos_right (hf.symm ▸ neg_pos.mpr hd) (by positivity)⟩

theorem at_seam (ha : 0<P.a) (he : P.h^2=4*P.a*P.b) (hh : P.cubic P.z=0) : seam P := by
  constructor
  · have hv:=key_b P ha.ne'
    rw [he,sub_self] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by positivity)
  have hv:=key_d P
  rw [hh,neg_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

theorem opened.valid (h : opened P) (v : full P) : (cutLift P).Valid := by
  obtain ⟨hv,he⟩:=(opened_iff v.1).mp h
  have hh : 0<RawBase.poly P.1 0:= by
    change 0<P.cubic 0; unfold Base.cubic;linarith only [v.2.2.1]
  obtain ⟨_,hu,hh⟩:=RawBase.descend v.2.1 hh he
  exact hh.valid hu.1 hv

theorem BaseRaised (h : P.Raised f) (hs : P.cubic P.z=0) : adheres P f := by
  let g : ℝ→Base:= fun t:ℝ => (((P.a,P.b),(P.h,t)),P.z)
  have hc : Continuous g := by unfold g;fun_prop
  have ht : Tendsto g (𝓝[>] P.d) (𝓝 P) := by
    have he : g P.d=P:=rfl
    simpa only [he] using (hc.tendsto P.d).mono_left (nhdsWithin_le_nhds (s:=Ioi P.d))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,h] with t hv hh
  have hg : FieldGap (g t):=hh.1.1.gap
  refine ⟨(opened_iff hg.1).mpr ⟨hg,?_⟩,hh⟩
  have he:=P.diff t P.d P.z
  change (g t).cubic (g t).z-P.cubic P.z=(P.d-t)*(1+P.z^2) at he
  rw [hs,sub_zero] at he
  exact he.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hv) (by positivity))

theorem start {m : SecWeak.Contact.Motion} {s : ℝ} (h : m.Collision s)
    (hf : ∀ t∈Ico 0 s,(m.edge t).Raised f) : adheres (m.edge s) f := by
  have hs : s∈closure (Ico 0 s) := by rw [closure_Ico h.hits.1.ne];exact right_mem_Icc.mpr h.hits.1.le
  exact closure_minimal (t:={x : ℝ | adheres (m.edge x) f}) (fun x hx=>BaseRaised (hf x hx) (m.edge_wall x).1)
    (isClosed_closure.preimage m.cEdge) hs

end Chambers.Sct.Cut