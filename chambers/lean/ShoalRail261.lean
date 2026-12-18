import ShoalDeck261

/-! Comparison of the first turns of the two branches. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {j:ℝ}
theorem turning {L:Way a c j} (h:Wire.Turn L) (hd:Deck v a c) (hj:j^2=1) :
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
  have hh : (z 0).2=h.height w:=by simp [z,Wire.Turn.height]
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

theorem of_knot (c:Knot v) (hc:North v m) (hw:High (decode v)) (he:(decode v).A+c.h=m.2)
    (hj:j^2=1):Nonempty (Rail v m j ((decode v).A-c.M)):=by
  obtain ⟨a,ha⟩:=deck hc hw he
  obtain ⟨L⟩:=ha.way hj
  obtain ⟨h⟩:=Wire.turn L hj hw.mode.2.2.1
  have hh: a v=m:=(ha.solve.self_of_nhds).unique hw hc
  rw [←hh,←h.value]
  exact (turning h ha hj).self_of_nhds

theorem circuit_height {v:Site} {m:Plane} {b d:ℝ} (hw:High (decode v)) (hc:North v m)
    (r:Rail v m 1 b) (s:Rail v m (-1) d) (he:circuit (F v)):b=d:=by
  obtain ⟨n,hk,hh⟩:=hw.curl he
  have h:=hk.unique hw hc
  subst n
  obtain ⟨z⟩:=hc.curve hw hh
  have hk:ChamberSingleLoop.Profile (decode v):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,he,_⟩:=z.retime (ChamberSingleLoop.region hk z)
  exact (r.equal_turn (of_knot c hc hw he r.sign).some hc.toCrest).trans
    (s.equal_turn (of_knot c hc hw he s.sign).some hc.toCrest).symm

end Chambers.Sct.Jump.Shoal
