import SctStrongChart261

/-! A remaining one-cycle chamber has a strong
    neutral five-parameter representative in its
    closure. We retain the fixed central zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Menace
open Chambers.Affine
open FourCycles (Params)
open Bautin (model)
open Ascend (model_field)
variable {f g : Coeff} {p : Params} {m : Plane}

def Adjacent (f g : Coeff) (m : Plane) := ∃ᶠ H in 𝓝 g,JoinedIn U f H ∧ vel H m=0
theorem Adjacent.scale (h : Adjacent f g m) {c : ℝ} (hc : 0<c) : Adjacent f (c • g) m := by
  have hh : Continuous (fun u : Coeff=>c • u):=by fun_prop
  apply (hh.tendsto g).frequently
  apply h.mono
  rintro u ⟨hu,hm⟩
  exact ⟨hu.trans (joined_scale hu.target_mem hc),by rw [vel,smul_hom,←vel,hm,smul_zero]⟩
theorem Adjacent.push {A : Matrix2} {u : Plane} {k : Coeff} (h : Adjacent f g m)
    (ha : 0<determinant A) (hv : Pushes A u g k) : Adjacent f k (act A m+u) := by
  have hc : Continuous (change A u):=change_cont continuous_const continuous_const continuous_id (fun _=>ha.ne')
  have he:=(change_spec A u g ha.ne').unique hv
  rw [←he];apply (hc.tendsto g).frequently
  apply h.mono
  rintro q ⟨hj,hm⟩
  have hp:=change_spec A u q ha.ne'
  exact ⟨hj.trans (hp.joined ha hj.target_mem),by rw [hp.forward,hm,act_zero]⟩

theorem Touch.adjacent (k : Touch f) : Adjacent (reverse f) (raw k.c).make k.m:=by
  have hc : Tendsto (fun u=>reverse (k.P.F 0 u)) (𝓝[>] k.t) (𝓝 (reverse k.F)):=
    ((reverse_cont.comp (k.P.continuousF 0)).tendsto _).mono_left nhdsWithin_le_nhds
  have hA : Adjacent (reverse f) (reverse k.F) 0:=by
    apply hc.frequently
    exact k.incoming.frequently.mono fun _ h=>⟨reverse_joins h.2.2,(sole_reverse h.1.sole).1⟩
  simpa only [act_zero,zero_add] using hA.push k.mat_pos k.push

theorem Touch.loop_free (k : Touch f) : ¬circuit (raw k.c).make:=by
  intro he
  have hz:=k.push.inverse.orbital.carry_circuit he
  have hh:=(reflect_frame _).carry_circuit hz
  rw [reverse,reflect_twice] at hh
  apply k.safe
  simpa only [neg_one_smul,neg_neg,Touch.F] using Chambers.reverse_circuit hh

theorem demand (hp : p.indefinite) (hq : p.q<1/3) (hy : 0<m.2)
    (hs : loneSink (model p) m) (hn : neutral (model p)) : deep p :=by
  obtain ⟨G,P,r,hr,hd⟩:=(Return.neutral_iff_return _).mp hn
  have hu:=hs.1.surrounds _ hr.periodic
  rw [model_field] at hr
  have ht : p.field.trace m<0:=by rw [←model_field,field_trace];exact hs.2
  have hz : p.field.eval m=0:=by rw [←model_field,field_eval];exact hs.1.1
  have hG:=Ascend.strong_orbit hr.periodic hz (FourCycles.Saddle.chart p).hor_T ht.ne hu
  have hm : m∈p.field.marks:=⟨G,hG⟩
  exact ChamberInputs.indefinite_sink hp (fun e=> (hq.not_ge e).elim)
    ⟨(FourCycles.disk_marks p.field).subset_good hm,ht⟩ hy hG hr hd.le

structure StrongLimit (f : Coeff) where
  p : Params
  m : Plane
  range : p.indefinite
  score : deep p
  sink : loneSink (model p) m
  height : 0<m.2
  tangent : neutral (model p)
  safe : ¬circuit (model p)
  side : Adjacent (reverse f) (model p) m

theorem Touch.limit (k : Touch f) (hb : 0<k.c.B) : Nonempty (StrongLimit f):=by
  let b:=raw k.c
  obtain ⟨w⟩:=k.range.pos_roots hb
  let s:=w.change.scale
  have hs : 0<s:=inv_pos.mpr (mul_pos hb w.hs)
  let M:=Ascend.matrix (p:=b) w
  have ha : 0<determinant M:=by
    change 0<w.change.scale*w.s⁻¹-0*0
    simpa only [zero_mul,sub_zero] using mul_pos hs (inv_pos.mpr w.hs)
  have hp:=Ascend.push_model (p:=b) w
  have hm:=(k.sink.scale hs).push hp
  have hy:=Tests.Roots.mot w k.mark
  have hn:=hp.orbital.carry_neutral (scale_neutral hs k.unit)
  have hu:=k.range.indefinite w
  have hv:=demand hu k.index hy hm hn
  have hc : ¬circuit (model w.params):=by
    intro he
    have hb:=(hp.inverse.orbital.carry_circuit he)
    have he:=scale_circuit (inv_pos.mpr hs) hb
    change circuit (s⁻¹ • s • _) at he
    rw [inv_smul_smul₀ hs.ne'] at he
    exact k.loop_free he
  exact ⟨⟨_,_,hu,hv,hm,hy,hn,hc,(k.adjacent.scale hs).push ha hp⟩⟩

end Chambers.Sct.Menace

namespace Chambers.Sct
open Chambers.Affine Menace
def StrongReach := ∀ f, sizes f 0=(1,1) → Nonempty (StrongLimit f) → Base.negativeAccess f
theorem StrongReach.singles (h : StrongReach) : SinglesReach:=by
  apply AllTouches.singles
  rintro f ho ⟨k⟩
  exact (k.positive (congrArg Prod.fst ho)).elim id (fun hv=>h f ho (k.limit hv))
theorem singles_limit {x : Row} (hx : x∈singles) :
    Base.negativeAccess (reflect x) ∨ Nonempty (StrongLimit (reflect x)):=by
  rcases singles_touch hx with h|k
  · exact .inl h
  obtain ⟨k⟩:=k
  obtain ⟨_,_,_,_,_,he⟩:=row_spec x hx.1
  exact (k.positive (congrArg Prod.fst (he.trans hx.2))).imp_right k.limit
end Chambers.Sct
