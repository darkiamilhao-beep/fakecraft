# Texturas do Fake Craft

As texturas fotográficas enviadas pelo usuário foram recortadas e reunidas em `fakecraft-photo-atlas.webp`, carregado por `js/game.js`.

## Mapa do atlas

Atlas WebP de 128 × 128 px, grade 4 × 4 (cada célula mede 32 × 32 px). Índices em ordem de leitura, da esquerda para a direita e de cima para baixo:

| Índice | Conteúdo |
|---:|---|
| 0–1 | Pedra sedimentar: faces laterais e superior |
| 2–3 | Pedregulho: faces laterais e superior |
| 4–5 | Tijolo: faces laterais e superior |
| 6 | Lama úmida |
| 7 | Barro seco |
| 8 | Vidro transparente: reflexos e bordas derivados da foto |
| 9 | Vidro fosco: reflexos e bordas derivados da foto |
| 10 | Arbusto com frutos alaranjados |
| 11 | Arbusto de uvas |
| 12 | Arbusto de frutos azuis |
| 13 | Arbusto de frutos amarelos |
| 14 | Arbusto Limol |
| 15 | Reserva transparente |

As imagens de arbustos usam recortes com transparência para serem aplicados em planos cruzados 3D, mantendo troncos, galhos, flores, frutos e balanço animado no modelo do jogo.

Os blocos de pedra, pedregulho, tijolo, lama e barro usam materiais separados para as faces laterais e superiores. O vidro usa mapas transparentes para preservar a visão através do bloco.

Os arquivos originais de referência permanecem fora do repositório; o atlas é a versão compactada e pronta para uso no jogo.
