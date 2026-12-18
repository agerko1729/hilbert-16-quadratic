import HoldBud261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel AlignMark
variable {a:Pair}
private theorem hi:(1:ℝ)^2=1:=by norm_num
private theorem hj:(-1:ℝ)^2=1:=by norm_num
theorem RailData.across (h:a.RailData) (ha:angularTag (a.form 0)=1) (hb:0<a.β)
    (hs:Shadow (a.form (-a.β))):Absent (a.form (-a.β)) (-1,0):=by
  let b:=a.swing
  let A:=fun t=>(b.bud t).swing
  let G:=fun t=>(A t).form (-(A t).β)
  have hr(t:ℝ):G t=Sct.reverse (b.petal t):=by
    have hh: -(A t).β= -(-(b.bud t).β):=rfl
    unfold G; rw [hh];exact (b.bud t).swivel _
  have hc:Continuous G:=by rw [funext hr];exact Sct.reverse_cont.comp b.petal_cont
  have hg:G 0=a.form (-a.β):=by simp [G,A,b,bud0,Pair.swing]
  have he:Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (a.form (-a.β))):=hg ▸ (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hs':=he.eventually (hs.near (h.simple _) (h.inf _).1)
  have hi':=he.eventually (Hopf.angular_persists (h.inf _).1)
  have hn: tr (b.form (-b.β)) (-1,0)≠0:=by rw [b.rate];simp [b,Pair.swing];linarith only [hb]
  apply Absent.returned
  rw [show a.β= -b.β by simp [b,Pair.swing]]
  apply absent h.swing.good hj hn
  intro K hK hk
  have hh:∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 a.β:=Ioo_mem_nhdsGT hb
  obtain ⟨t,ht,hb',hs,ha'⟩:=(hh.and ((h.swing.buds.filter_mono nhdsWithin_le_nhds).and (hs'.and hi'))).exists
  have hy:b.β+t<0:=by simp [b,Pair.swing];linarith only [ht.2]
  have hv:=h.swing.petal hb' ht.1 hy hK hk
  let c:=A t
  have he:c.RailData:=hb'.swing
  have hrev:Pushes mirror2 0 (-(b.petal t)) (G t):=by rw [hr];exact mirror_push _
  have hj:=hv.rev.push hrev
  rw [unmoved] at hj
  have hp:0<c.β:=neg_pos.mpr hy
  have hz:vel (G t) (1,0)=0:=c.root hi
  have ht:tr (G t) (1,0)=0:=by change tr (c.form (-c.β)) _=_;rw [rate];ring
  have hu:tr (G t) (-1,0)<0:=by change tr (c.form (-c.β)) _<_;rw [rate];linarith only [hp]
  have hm:Tests.At (G t) (1,0):=⟨hz,c.regular_axis he.good hi,.inl (by rw [field_trace,ht])⟩
  obtain ⟨z,hz,hf,hh⟩:=Duplex.behind hm hj (by norm_num) ((hs _ hz).resolve_left ht.ge.not_gt)
    (he.inf _).1 (he.inf _).2 (ha'.trans ((a.angle_static _ 0).trans ha)) hu
  exact ((hs z hz).resolve_right hf).not_gt hh
end Chambers.Twin.Pair