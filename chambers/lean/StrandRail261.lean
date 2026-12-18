import StrandTurn261

/-! The two continued arcs have decreasing
    ordinate up to their first horizontal turn. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {c:Knot v} {j b:ℝ} {a:Site→Plane} {m:Plane}
structure Rail (v:Site) (m:Plane) (j b:ℝ) where
  sign:j^2=1
  pos:0<b
  small:b<(decode v).A
  top:(decode v).A<m.2
  z:ℝ→Plane
  start:z 0=((decode v).xNull b,b)
  limit:Tendsto z atBot (𝓝 m)
  ode:∀ t≤0,HasDerivAt z (vel (j • F v) (z t)) t
  down:∀ t<0,(vel (j • F v) (z t)).2<0

theorem Turn.rail {L:Way a c j} (h:Turn L) (hd:Data v a c) (hj:j^2=1) :
    ∀ᶠ w in 𝓝 v,Nonempty (Rail w (a w) j (h.height w)):=by
  have hc:Continuous (fun w:Site=>(decode w).A):=continuous_snd.fst
  have hy:0<h.height v:=by rw [h.value];exact sub_pos.mpr c.positive
  have hy':h.height v<(decode v).A:=by rw [h.value];exact sub_lt_self _ c.bottom
  have hh:(decode v).A<(a v).2:=by rw [←hd.high];exact lt_add_of_pos_right _ c.top
  have ht:=h.analytic.continuousAt
  filter_upwards [h.flow,L.solve,L.converges,ht.eventually_const_lt hy,ht.eventually_lt hc.continuousAt hy',
    hc.continuousAt.eventually_lt hd.smooth.continuousAt.snd hh] with w hf hs hl hpos hlo hhi
  let z:=fun t:ℝ=>L.g (w,t+h.time w)
  have hn:j≠0:=by intro e;norm_num [e] at hj
  have he: (vel (j • F w) (z 0)).2=0:=by simpa [vert,z] using hf.2.1
  rw [scaled] at he
  have hk: ((decode w).field.eval (z 0)).2=0:=(mul_eq_zero.mp he).resolve_left hn
  have hh : (z 0).2=h.height w:=by simp [z,height]
  have heq:z 0=((decode w).xNull (h.height w),h.height w):=by
    apply ChamberHomoclinic.agree (p:=decode w) (y:=((decode w).xNull (h.height w),h.height w)) (hh.trans_ne hpos.ne') hh
    rw [hk,Params.field_nullcline _ hpos.ne']
  have hh':Tendsto (fun t:ℝ=>t+h.time w) atBot atBot:=tendsto_atBot_add_const_right _ _ tendsto_id
  refine ⟨⟨hj,hpos,hlo,hhi,z,heq,hl.comp hh',?_,?_⟩⟩
  · intro t ht
    have hx: t+h.time w<L.δ:=lt_of_le_of_lt (add_le_of_nonpos_left ht) hf.1
    have ho:=(hs _ hx).2.scomp t ((hasDerivAt_id' t).add_const (h.time w))
    rw [one_smul] at ho
    exact ho
  exact fun t ht=>hf.2.2 _ (add_lt_of_neg_left _ ht)

namespace Rail
variable (r:Rail v m j b)
def y(t:ℝ):=(r.z t).2
theorem initial : r.y 0=b:=by rw [y,r.start]
theorem anti : StrictAntiOn r.y (Iic 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · exact fun t ht=>(r.ode t ht).continuousAt.snd.continuousWithinAt
  intro t ht
  rw [interior_Iic] at ht
  have hd:HasDerivAt r.y _ t:=(r.ode t ht.le).snd
  rw [hd.deriv];exact r.down _ ht
theorem distance {t:ℝ} (ht:t≤0) : r.y t < m.2:=by
  have hh:=r.anti (show t-1≤0 by linarith) ht (sub_lt_self t one_pos)
  apply hh.trans_le
  refine ge_of_tendsto r.limit.snd_nhds ?_
  filter_upwards [eventually_lt_atBot (t-1)] with s hs
  exact (r.anti (by change s≤0;linarith) (by change t-1≤0;linarith) hs).le
theorem crosses {y t:ℝ} (ht:t≤0) (hy:r.y t<y) (hm:y<m.2):∃ s<t,r.y s=y:=by
  obtain ⟨a,ha,hy'⟩:=((eventually_lt_atBot t).and (r.limit.snd_nhds.eventually_const_lt hm)).exists
  have hc:ContinuousOn r.y (Icc a t):=fun s hs=>(r.ode s (hs.2.trans ht)).continuousAt.snd.continuousWithinAt
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc' ha.le hc ⟨hy.le,hy'.le⟩
  exact ⟨s,hs.2.lt_of_ne (fun e=>hy.ne (e ▸ he)),he⟩
theorem still:(vel (j • F v) (r.z 0)).2=0:=by rw [scaled,r.start,Params.field_nullcline _ r.pos.ne'];simp
end Rail
end Chambers.Sct.Jump.Wire
