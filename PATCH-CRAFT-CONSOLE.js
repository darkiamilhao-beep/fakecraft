// Fake Craft — patch rápido de craft (cole no Console do navegador: F12 → Console → Enter)
// Funciona no HTML que você já está jogando, sem baixar arquivo novo.

(function () {
  try {
    // Libera grade 3x3 (não exige bancada no inventário)
    if (typeof mcHasTable === 'function') {
      window.mcHasTable = function () { return true; };
    }

    // Resultado do craft vai para o inventário e mostra mensagem
    window.mcTakeResult = function (e) {
      const R = mcFind && mcFind();
      if (!R) return;
      if (fcHeld && fcHeld.t && (fcHeld.t !== R.out || fcHeld.n + R.qty > (typeof MAX_STACK === 'number' ? MAX_STACK : 64))) return;
      for (let i = 0; i < 9; i++) {
        if (mcCraftT[i]) {
          mcCraftN[i]--;
          if (mcCraftN[i] <= 0) { mcCraftT[i] = 0; mcCraftN[i] = 0; }
        }
      }
      let left = R.qty;
      if (typeof addToInventory === 'function') {
        const added = addToInventory(R.out, R.qty);
        left = R.qty - added;
      }
      if (left > 0) {
        fcHeld = { t: R.out, n: (fcHeld && fcHeld.t === R.out ? fcHeld.n : 0) + left };
      } else if (typeof clearFcHeld === 'function') {
        clearFcHeld();
      } else {
        fcHeld = { t: 0, n: 0 };
      }
      mcMsg = 'Craft OK: ' + ((TYPES && TYPES[R.out] && TYPES[R.out].n) || ('#' + R.out)) + ' x' + R.qty;
      if (typeof renderFcGhost === 'function') renderFcGhost();
      if (e && typeof updateFcGhost === 'function') updateFcGhost(e.clientX, e.clientY);
      if (typeof syncInvTotals === 'function') syncInvTotals();
      if (typeof refreshHud === 'function') refreshHud();
      if (typeof drawInv === 'function') drawInv();
    };

    console.log('%cFake Craft: craft liberado. Abra o inventário (E), monte a receita e clique no resultado.', 'color:#8f8;font-size:14px');
    alert('Craft corrigido! Abra o inventário (E), coloque os itens na grade e clique no resultado à direita.');
  } catch (err) {
    console.error(err);
    alert('Não consegui aplicar o patch. Abra o Console (F12) e veja o erro.');
  }
})();
