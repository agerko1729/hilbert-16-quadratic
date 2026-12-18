import WallRoof261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable {p:Params} {f:Coeff} {z e L:ℝ}
def Row (f:Coeff) (z e L:ℝ) (p:Params):=p∈closure (garden f z e L)
theorem Row.keep (h:Row f z e L p) {F G:Params→ℝ} (hF:ContinuousAt F p) (hG:ContinuousAt G p)
    (hh:∀q∈garden f z e L,F q≤G q):F p≤G p:=by
  by_contra! hv
  obtain ⟨q,hq,hu⟩:=((mem_closure_iff_frequently.mp h).and_eventually (hG.eventually_lt hF hv)).exists
  exact hu.not_ge (hh q hq)
theorem Row.fit (h:Row f z e L p) (he:0<e):Rim p ∧ Frame e L p:=by
  have hi:0≤p.i:=h.keep continuousAt_const ci.continuousAt (fun _ h=>h.1.center.le)
  have hj:0≤p.j:=h.keep continuousAt_const cj.continuousAt (fun _ h=>h.1.other.le)
  have hv: |p.v| ≤ p.b:=h.keep cv.abs.continuousAt cb.continuousAt (fun _ h=>h.1.width.le)
  have hk: |p.k| ≤ |p.v|:=h.keep ck.abs.continuousAt cv.abs.continuousAt (fun _ h=>h.1.order)
  have hs:0≤p.k*p.v:=h.keep continuousAt_const (ck.mul cv).continuousAt (fun _ h=>h.1.side.le)
  have hn:1≤p.N:=h.keep continuousAt_const cN.continuousAt (fun _ h=>h.1.rim.high.le)
  have ht:p.num≤0:=h.keep cnum.continuousAt continuousAt_const (fun _ h=>h.1.sign)
  have hh:0≤p.v*p.width:=h.keep continuousAt_const (cv.mul cwidth).continuousAt (by
    intro q h
    change 0≤q.v*q.width
    have ha:=mul_pos h.1.side h.1.rim.trace
    exact (pos_of_mul_pos_right (by nlinarith only [ha]) (sq_nonneg q.k)).le)
  have hc:e*p.bounty*p.N^2≤p.M:=h.keep ((continuous_const.mul cbounty).mul (cN.pow 2)).continuousAt
    cM.continuousAt (fun _ h=>h.2.2.mass)
  have hN:0<p.N:=zero_lt_one.trans_le hn
  have hM:0<p.M:=(mul_pos (mul_pos he p.give) (sq_pos_of_pos hN)).trans_le hc
  have hB:0<p.B:=add_pos_of_pos_of_nonneg zero_lt_one ((abs_nonneg _).trans hv)
  have hp:0<p.i*p.j:=pos_of_mul_pos_left hM hB.le
  have hi:=pos_of_mul_pos_left hp hj
  have hj:=pos_of_mul_pos_right hp hi.le
  have hf:Frame e L p:=⟨h.keep cN.continuousAt continuousAt_const (fun _ h=>h.2.2.upper),
    h.keep (continuous_const.mul (cN.pow 2)).continuousAt (cwidth.pow 2).continuousAt (fun _ h=>h.2.2.edge),
    hc,h.keep ((continuous_const.mul cbounty).mul (cN.pow 4)).continuousAt
      ((continuous_energy hi hj).pow 2) (fun _ h=>h.2.2.distance)⟩
  have hE:0<p.energy^2:=(mul_pos (mul_pos he p.give) (pow_pos hN 4)).trans_le hf.distance
  have hvn:p.v≠0:=by
    intro hn
    have hz:p.k=0:=by rw [hn,abs_zero] at hk;exact abs_nonpos_iff.mp hk
    simp [energy,i,j,hz,hn] at hE
  have hb:0<p.b:=(abs_pos.mpr hvn).trans_le hv
  have hu:0<p.width^2:=(mul_pos he (sq_pos_of_pos hN)).trans_le hf.edge
  have hne:p.width≠0:=by rintro hz;simp [hz] at hu
  have ha:0<p.v*p.width:=lt_of_le_of_ne hh (Ne.symm (mul_ne_zero hvn hne))
  have hz:p.k≠0:=by
    intro hk
    have hw:3*p.num=p.b*(p.v*p.width):=by unfold num H width N i;rw [hk];ring
    linarith only [hw,ht,mul_pos hb ha]
  have hs:0<p.k*p.v:=lt_of_le_of_ne hs (Ne.symm (mul_ne_zero hz hvn))
  have hd:0<p.k*p.width:=pos_of_mul_pos_right (by nlinarith only [mul_pos hs ha]) (sq_nonneg p.v)
  exact ⟨⟨⟨hs,hb,hi⟩,hv,hk,hj,hd,ht⟩,hf⟩
theorem Row.edge (h:Row f z e L p) (he:0<e):Edge f (p.point z):=by
  have hs:=(h.fit he).1.toSeed
  have hc:ContinuousAt (fun q:Params=>q.point z) p:=(hs.smooth_b z).continuousAt.prodMk hs.smooth_r.continuousAt
  have ht:∃ᶠ q in 𝓝 p,Edge f (q.point z):=(mem_closure_iff_frequently.mp h).mono (fun _ h=>h.2.1)
  have hh:p.point z∈closure (closure (riders f)):=mem_closure_iff_frequently.mpr (hc.tendsto.frequently ht)
  rwa [closure_closure] at hh
end Chambers.Sct.Hold.Wall.Params