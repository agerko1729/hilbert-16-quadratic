import RichField261
import SingleVacant261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel AlignMark
variable {f g : Coeff} {M:Matrix2} {u : Plane} {a : Pair}
def Shadow (f:Coeff) := ∀p,vel f p=0 → tr f p<0 ∨ Forward f p
theorem Shadow.push (h:Shadow f) (hg:Pushes M u f g) (hM:0<determinant M) : Shadow g := by
  intro q hq
  obtain ⟨p,rfl⟩:=surj_frame hg q
  rw [(hg.eigenvalues p).1]
  exact (h p ((frame_zeros hg p).mp hq)).imp_right (fun ha=>ha.push hg hM)
theorem Shadow.near (h:Shadow f) (hs:SimpleZeros f) (hi:¬badInfinity f) :
    ∀ᶠ g in 𝓝 f,Shadow g := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, tr g (b p g)<0 ∨ Forward g (b p g) := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    rcases h p hp with ht|ht
    · exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const ht)).mono fun _ h => .inl h
    exact (hc.eventually ht.near).mono fun _ h => .inr h
  filter_upwards [hh,hbij] with g hh hg p hp
  obtain ⟨q,hq,rfl⟩ := hg.2.2 hp
  exact hh q hq
theorem RailData.behind (h : a.RailData) (ha : angularTag (a.form 0)=1) (hb : 0<a.β)
    (hf : a.quantity<0) (hs : Shadow (a.form (-a.β))) :
    Absent (a.form (-a.β)) (-1,0) := by
  apply Absent.returned
  rw [←neg_neg a.β]
  let e := -a.β
  have hi : (1:ℝ)^2=1 := by norm_num
  have hj : (-1:ℝ)^2=1 := by norm_num
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hn : tr (a.form e) (-1,0)<0 := by rw [rate];linarith only [hb]
  apply absent h.swing.good hj (by rw [swing_rate];exact neg_ne_zero.mpr hn.ne)
  intro K hg hu
  obtain ⟨R,hR,hh⟩ := Hopf.cubic (a.root hi) ht (a.regular_axis h.good hi) hf.ne
  have hc := a.cont.tendsto e
  have he := hc.eventually (hs.near (h.simple e) (h.inf e).1)
  have hw := (hc.prodMk_nhds tendsto_const_nhds).eventually (hh R hR)
  have hv : ∀ᶠ t in 𝓝[>] e,e<t := self_mem_nhdsWithin
  have he' := ((eventually_lt_nhds (show e<a.β by dsimp [e];linarith only [hb])).and he).and hw
  obtain ⟨t,ht',⟨hsmall,hs⟩,hG⟩ := (hv.and (he'.filter_mono nhdsWithin_le_nhds)).exists
  have hn:tr (a.form t) (-1,0)<0 := by rw [rate];linarith only [hsmall]
  have hm : 0<tr (a.form t) (1,0) := by rw [a.rate];linarith only [ht']
  obtain ⟨G,hG,_⟩ := (hG (a.root hi)).2 (mul_neg_of_pos_of_neg hm hf)
  have hu' : Tests.At (a.form t) (1,0) := ⟨a.root hi,a.regular_axis h.good hi,.inr ⟨G,hG.1.1.1,hG.1.2.2⟩⟩
  have hp := h.swing.powers hj (neg_lt_neg ht') (by rw [swing_rate];exact neg_pos.mpr hn) hg hu
  have hr := hp.rev.push (a.swing.swing_push (-t))
  have hh : a.swing.swing=a := by simp [Pair.swing]
  rw [hh,neg_neg,unmoved] at hr
  obtain ⟨z,hz,he,hz'⟩ := Duplex.behind hu' hr (by norm_num)
    ((hs _ (a.root hi)).resolve_left hm.not_gt) (h.inf t).1 (h.inf t).2
    ((a.angle_static t 0).trans ha) hn
  exact ((hs z hz).resolve_right he).not_gt hz'

end Chambers.Twin.Pair
namespace Chambers.Sct.Rich
theorem Box.shadow {P:Base} {r:ℝ} (h:Box P r) : Twin.Pair.Shadow P.W := by
  intro p hp
  by_cases hy:p.2=0
  · rcases axis_zero hp hy with rfl|rfl
    · exact .inr fun q hq _=>(SecWeak.rotor ..).rot q hq
    exact .inr h.front
  exact .inl (h.reverse hp hy).2
end Chambers.Sct.Rich